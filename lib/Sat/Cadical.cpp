/********************************************************************
  *
 * BEGIN DATE: May, 2022
 *
Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in
all copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN
THE SOFTWARE.
********************************************************************/

#include "stp/Sat/Cadical.h"
#include <unordered_set>
#include <algorithm>
#include <climits>
#include <cstdlib>
#include <deque>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <string>
using std::vector;

namespace stp
{

// Turns preferDecisions() into decisions: an external propagator that
// proposes the hinted literals, in order, whenever CaDiCaL asks it for a
// decision, until each has been proposed once. That is all it does -- it
// propagates nothing, adds no clauses, and accepts every model -- so
// CaDiCaL's search is its own except for where it starts. Proposing a hint
// again after every backtrack was measured to pin the search to the seeded
// values for its whole length: two refutations that take a few seconds
// without hints ran past a minute with it. Seeded once, the values persist
// only as CaDiCaL's own saved phases, which its search may then overrule.
//
// CaDiCaL requires a proposed literal to be unassigned: proposing an
// assigned or root-fixed one is an API violation, not a no-op. So the
// propagator keeps the assignment of every variable it observes from the
// notifications, in the shape the IPASIR-UP contract lays them out: a
// batch of assignments per notification, a mark per new decision level, and
// a backtrack that unassigns everything above a level. Root-level
// assignments arrive the same way -- a variable fixed before it was
// observed is notified when it is, and CaDiCaL repeats the root level after
// compacting, hence the idempotence -- so a fixed variable stays assigned
// here and is never proposed. Chronological backtracking keeps some
// assignments that were notified above the level it returns to; CaDiCaL
// notifies those again afterwards, which the same idempotence absorbs.
//
// Only on the 3.x line, whose propagator interface this is written to; an
// older CaDiCaL declines every hint in preferDecisions() below and never
// constructs one of these, so it needs only a complete type to destroy.
#if defined(CADICAL_MAJOR) && CADICAL_MAJOR >= 3
class Cadical::DecisionHints : public CaDiCaL::ExternalPropagator
{
public:
  // A literal in CaDiCaL's external numbering.
  void hint(int lit)
  {
    grow(std::abs(lit));
    queue.push_back(lit);
  }

  void notify_assignment(const std::vector<int>& lits) override
  {
    for (int lit : lits)
    {
      const int v = std::abs(lit);
      grow(v);
      const int8_t value = lit < 0 ? -1 : 1;
      if (assigned[v] != 0)
      {
        assert(assigned[v] == value && "an observed variable notified twice "
                                       "with different values");
        continue;
      }
      assigned[v] = value;
      trail.push_back(v);
    }
  }

  void notify_new_decision_level() override
  {
    levels.push_back(trail.size());
  }

  void notify_backtrack(size_t new_level) override
  {
    if (new_level >= levels.size())
      return; // nothing above that level was ever notified
    const size_t keep = levels[new_level];
    levels.resize(new_level);
    while (trail.size() > keep)
    {
      const int v = trail.back();
      trail.pop_back();
      assigned[v] = 0;
    }
  }

  bool cb_check_found_model(const std::vector<int>& /*model*/) override
  {
    return true;
  }

  int cb_decide() override
  {
    while (!queue.empty())
    {
      const int lit = queue.front();
      queue.pop_front();
      if (assigned[std::abs(lit)] == 0)
        return lit;
    }
    return 0;
  }

  int cb_propagate() override { return 0; }
  int cb_add_reason_clause_lit(int /*propagated_lit*/) override { return 0; }
  bool cb_has_external_clause(bool& /*is_forgettable*/) override
  {
    return false;
  }
  int cb_add_external_clause_lit() override { return 0; }

private:
  void grow(int v)
  {
    if ((size_t)v >= assigned.size())
      assigned.resize((size_t)v + 1, 0);
  }

  std::vector<int8_t> assigned; // by variable: the current value, 0 open
  std::vector<int> trail;       // observed variables in assignment order
  std::vector<size_t> levels;   // trail size at each decision level
  std::deque<int> queue;        // literals to propose, oldest first
};
#else
class Cadical::DecisionHints
{
};
#endif

#if defined(STP_CADICAL_HAS_CLAUSE_IMPORT)
// Learned clauses out through CaDiCaL's Learner, shared clauses in through
// the import extension. Only clauses over the variables that existed when
// the exchange connected leave: anything later (a refinement lemma's fresh
// variables, a factor extension variable) is numbered by this copy alone.
// CaDiCaL's external numbering is what both directions speak, which is the
// numbering every copy forked at one point before the search shares, factor
// translation included.
class Cadical::Exchange : public CaDiCaL::Learner,
                          public CaDiCaL::ClauseImporter
{
public:
  Exchange(SATSolver::ClauseExchange& target,
           const SATSolver::ExchangeSettings& settings, int variables)
      : target(target), settings(settings), variables(variables)
  {
  }

  bool learning(int size) override
  {
    return size >= 1 && size <= (int)settings.maxSize;
  }
  void learn(int lit) override
  {
    if (lit)
    {
      if (std::abs(lit) > variables)
        spoiled = true;
      else
        buffer.push_back(lit);
      return;
    }
    if (spoiled || buffer.empty())
      ++filtered;
    else
    {
      target.learned(buffer.data(), buffer.size());
      ++exported;
    }
    buffer.clear();
    spoiled = false;
  }
  int import_interval() override { return settings.importInterval; }
  int import_budget() override
  {
    // The exchange learns the poll's real cap: with no budget set that is
    // this backend's own.
    const int cap = settings.importBudget > 0 ? settings.importBudget : 1 << 14;
    target.beginImport(size_t(cap));
    return cap;
  }
  bool import_clause(std::vector<int>& clause) override
  {
    // A literal beyond the shared variables names something this copy
    // numbered on its own: such a clause is never handed over. INT_MIN has
    // no magnitude to compare, and a skipped clause is cleared before the
    // next, so an exchange that appends rather than assigns adds nothing.
    clause.clear();
    while (target.next(clause))
    {
      bool shared = !clause.empty();
      for (int lit : clause)
        shared = shared && lit != 0 && lit != INT_MIN &&
                 std::abs(lit) <= variables;
      if (shared)
        return true;
      ++skipped;
      clause.clear();
    }
    return false;
  }

  SATSolver::ClauseExchange& target;
  const SATSolver::ExchangeSettings settings;
  const int variables;
  std::vector<int> buffer;
  bool spoiled = false;
  // Clauses kept back on export, and handed over but not shared on import.
  uint64_t exported = 0, filtered = 0, skipped = 0;
};
#else
class Cadical::Exchange
{
};
#endif

uint32_t Cadical::nVars() const
{
  // Unlike other solvers Cadical doesn't need to be told about the variable in advance.
  return next_variable;
}

bool Cadical::simplify()
{
  s->simplify();
  return false;
}

int Cadical::nClauses()
{
  // Active irredundant clauses: what remains of the input after CaDiCaL's
  // preprocessing, which is the post-simplify() count nClauses() promises.
  // Learnt clauses are counted separately (redundant()) and excluded.
  return (int)s->irredundant();
}

void Cadical::setMaxConflicts(int64_t _max_confl)
{
  assert(_max_confl >= 0);
  max_confl = _max_confl;
}

void Cadical::clearMaxConflicts()
{
  // CaDiCaL drops its own limit when solve() returns; this is the copy
  // solveInternal() would re-arm it from.
  max_confl = -1;
}

 //    0 = UNSOLVED     (limit reached or interrupted through 'terminate')
 //   10 = SATISFIABLE
 //   20 = UNSATISFIABLE
bool Cadical::solveInternal(bool& timeout_expired)
{
  // Cadical's conflict limit only applies to the next solve() call and is
  // reset once it returns, so it has to be re-armed here. Cadical exposes no
  // count of the conflicts it has used, so unlike the time budget this one
  // cannot be made to span the whole query: each call gets the full figure.
  if (max_confl >= 0)
  {
    const int budget =
        (int)std::min(max_confl, (int64_t)std::numeric_limits<int>::max());
    s->limit("conflicts", budget);
  }

  // The Terminator reads the query's deadline and the external stop request
  // from the base class, so this only needs connecting -- there is nothing
  // to re-arm. An interrupt can arrive with no time budget at all, so the
  // stop poll connects it too.
  if (hasTimeLimit() || hasStopPoll())
  {
    s->connect_terminator(&time_limit);
  }

  if (factor_enabled && ext_of_stp.size() <= next_variable)
    declareNewVariables();

  searched = true;
  auto ret = s->solve();
  if (ret == 0)
  {
    timeout_expired = true;
  }
  return ret == 10;
}

bool Cadical::solveWithAssumptionsInternal(const vec_literals& assumps,
                                           bool& timeout_expired)
{
  // Assumptions hold for the next solve() call only, which is exactly the
  // semantics solveWithAssumptions promises. Literal conversion as in
  // addClause -- including the factor translation: an assumption placed
  // under a raw STP index would bind a different CaDiCaL variable than the
  // clauses use, silently constraining nothing. Declaration must also
  // happen before the assumption names the variable, not first inside
  // solveInternal: an assumed variable no clause has mentioned yet would
  // otherwise be imported undeclared, and the range declared for it
  // afterwards would map it elsewhere for the rest of the session.
  //
  // Guarded exactly as the other two call sites are: declareNewVariables()
  // asserts that factoring is on and that there is a gap to close, so an
  // unguarded call aborts on the first assumption solve of a build without
  // factoring -- which is every default build.
  if (factor_enabled && ext_of_stp.size() <= next_variable)
    declareNewVariables();
  for (int i = 0; i < assumps.size(); i++)
  {
    uint32_t var = assumps[i].x >> 1;
    uint32_t polarity = assumps[i].x & 1;
    if (factor_enabled)
      var = (uint32_t)ext_of_stp[var];
    s->assume(polarity ? -(int)var : (int)var);
  }

  return solveInternal(timeout_expired);
}

Cadical::Cadical() : Cadical(CadicalOptions{}) {}

Cadical::Cadical(const CadicalOptions& requested)
    : options(requested), time_limit(*this)
{
  // Own the backend while validating: a rejected option must not leak it.
  auto backend = std::make_unique<CaDiCaL::Solver>();
  s = backend.get();
  s->set("quiet",1);
  // Probe for the "inprobing" option (CaDiCaL 3.x) while the
  // configuration window is certainly open: setting it to its current
  // value changes nothing but reports whether the option exists, which
  // lets a caller decide about a LIVE solver without touching it.
  inprobing_control = s->set("inprobing", s->get("inprobing"));
  applyOptions();
  backend.release();
}

void Cadical::applyOptions()
{
  const auto apply = [this](const char* name, const std::optional<int>& value) {
    if (!value)
      return;
    if (!s->set(name, *value))
      throw std::invalid_argument(std::string("--cadical-") + name +
                                  " is unavailable in this CaDiCaL build");
    // CaDiCaL's setter silently clamps out-of-range values. An explicit
    // command-line setting must either take effect exactly or be rejected.
    if (s->get(name) != *value)
      throw std::invalid_argument(std::string("--cadical-") + name + "=" +
                                  std::to_string(*value) +
                                  " is outside this CaDiCaL build's supported range");
  };
  apply("elim", options.elim);
  apply("elimmineff", options.elimmineff);
  apply("elimmaxeff", options.elimmaxeff);
}

Cadical::~Cadical()
{
#if defined(STP_CADICAL_HAS_CLAUSE_IMPORT)
  if (exchange)
    exchange->target.closing(exchangeCounters());
#endif
  // The propagator, if any, outlives the solver: `hints` is destroyed after
  // this body, and CaDiCaL's own destructor never calls back into it.
  delete s;
  s = nullptr;
}

void Cadical::printStats() const
{
  std::cerr << "CaDiCaL search: phase=" << s->get("phase")
            << " forcephase=" << s->get("forcephase")
            << " rephase=" << s->get("rephase")
            << " target=" << s->get("target") << '\n';
  std::cerr << "CaDiCaL elimination:";
  for (const char* name : {"elim", "elimmineff", "elimmaxeff"})
  {
    std::cerr << ' ' << name << '=';
    if (CaDiCaL::Solver::is_valid_option(name))
      std::cerr << s->get(name);
    else
      std::cerr << "unavailable";
  }
  std::cerr << std::endl;
#if defined(CADICAL_MAJOR) && CADICAL_MAJOR >= 3
  // These counters remain available in the UNKNOWN state produced by our
  // Terminator. Keep this compact: CaDiCaL's full reporter is several hundred
  // lines, while these are the search quantities benchmark logs consume.
  std::cerr << "CaDiCaL conflicts: "
            << s->get_statistic_value("conflicts") << std::endl;
  std::cerr << "CaDiCaL decisions: "
            << s->get_statistic_value("decisions") << std::endl;
  std::cerr << "CaDiCaL search propagations: "
            << s->get_statistic_value("propagations") << std::endl;
  std::cerr << "CaDiCaL search ticks: "
            << s->get_statistic_value("ticks") << std::endl;
#else
  // get_statistic_value() is unavailable in the oldest supported releases.
  s->statistics();
#endif
}

uint32_t Cadical::newVar()
{
  return ++next_variable;
}

void Cadical::setFrozen(uint32_t var)
{
  // Deliberately not s->freeze(var). Refinement encodes clauses over
  // these variables in later solve calls, which is safe here without
  // freezing: Cadical restores an eliminated variable the moment a new
  // clause mentions it, and extends every model over the eliminated
  // variables, so both the added clauses and the values the refinement
  // loop reads stay correct. Freezing instead would keep every
  // refinement-visible variable out of inprocessing whether or not any
  // lemma ever mentions it, which measures ~25% slower on the
  // wchains array-equality benchmarks (three-run A/B on wchains016ue:
  // 19.9-20.5s frozen against 15.9-16.0s restored). Solvers without
  // restoration (the simplifying Minisat family) genuinely need their
  // setFrozen; this one is a documented decision, not an omission.
  (void)var;
}

int Cadical::simplifyOnly()
{
  // Rounds of CaDiCaL's own preprocessing. It is allowed to decide the
  // formula outright, which is a perfectly good outcome for the caller:
  // what it wants is whatever ends up fixed at the root, and a solved
  // formula fixes everything.
  searched = true;
  return s->simplify();
}

int Cadical::rootFixed(unsigned x)
{
  // The same translation modelValue performs, and for the same reason:
  // bounded variable addition renumbers, so a variable STP names is not
  // necessarily the one CaDiCaL knows. newVar() already hands out
  // one-based numbers, so there is nothing further to add here -- an
  // off-by-one would read the neighbouring variable's verdict, which is a
  // fact about some other atom entirely.
  if (factor_enabled)
    x = (x < ext_of_stp.size()) ? (uint32_t)ext_of_stp[x] : 0;
  if (x == 0)
    return 0;
  return s->fixed((int)x);
}


bool Cadical::setSearchBiasInternal(SearchBias bias)
{
  // Cadical has named configurations of its own, so this is a straight
  // translation. "unsat" turns off stabilising search and the local-search
  // walker, keeping Cadical in focused, restart-heavy search; "sat" leaves it
  // stabilising and spends more effort on elimination and subsumption.
  //
  // Cadical only accepts a configuration "right after initialization", which
  // is why this is applied here rather than at solve time. Setting "quiet" in
  // the constructor doesn't spoil that: quiet and verbose are exempt from
  // Cadical's state check, and only adding a clause leaves the configuring
  // state.
  const char* config = nullptr;
  switch (bias)
  {
    case SearchBias::SAT:
      config = "sat";
      break;
    case SearchBias::UNSAT:
      config = "unsat";
      break;
    case SearchBias::NONE:
      return true; // nothing to do, which counts as honouring the request.
  }

  const bool accepted = s->configure(config);
  applyOptions();
  return accepted;
}

void Cadical::setVerbosity(int v)
{
  if (v ==0)
    {
      s->set("quiet",1);
      s->set("verbose",0);
    }
  else
    {
      s->set("quiet",0);
      s->set("verbose",1);
    }

}

bool Cadical::setSearchOptionsInternal(const SatSearchOptions& options)
{
  for (const auto& option : options.entries())
    if (option.value >= 0)
    {
      const std::string name(option.name);
      const int maximum = name == "target" || name == "rephase" ? 2 : 1;
      if (option.value > maximum || !s->set(option.name, option.value) ||
          s->get(option.name) != option.value)
        throw std::invalid_argument("CaDiCaL rejected a search option");
    }
  return true;
}

bool Cadical::okay()
    const // FALSE means solver is in a conflicting state
{
  return s->state() != CaDiCaL::State::UNSATISFIED; 
}

// Enabling factor commits every later clause and model lookup to the
// translation table (see the header): declared variables are the only ones
// factor's contract allows, and CaDiCaL places each declared range itself.
// Only ever called while the solver is still empty (CONFIGURING), which is
// the one state "factor" may be set in.
bool Cadical::enableBVAInternal()
{
#ifdef STP_CADICAL_HAS_FACTOR
  s->set("factor", 1);
  factor_enabled = true;
  return true;
#else
  // Building against a pre-3.0 CaDiCaL, where enabling factor was either
  // impossible or untested; solving is unaffected.
  return false;
#endif
}

// Incremental lazy backtracking, CaDiCaL's "ilb". Mode 1: on a new solve
// whose assumptions extend a prefix of the previous call's, CaDiCaL
// backtracks only to the first difference and keeps the shared trail,
// instead of re-deciding and re-propagating everything from the root -- and
// a call with no assumptions keeps nothing (sort_and_reuse_assumptions
// backtracks to the root outright). Mode 2 keeps the whole trail whether or
// not the call carries assumptions, so a clause added between calls unwinds
// it only as far as the level that falsifies the clause. The incremental
// driver asks for mode 1, measured equal to mode 2 on the many-small-queries
// workloads it targets, where every call carries assumptions; the batch
// pipeline's refinement loop asks for mode 2, because its calls carry none.
bool Cadical::enableTrailReuseInternal(TrailReuse scope)
{
  // Like factor, "ilb" may only be set while the solver is still in its
  // configuration window; the driver's size gate therefore works by
  // rebuilding onto a fresh solver rather than by toggling. A CaDiCaL whose
  // "ilb" is a plain switch (the 2.x line) declines the value 2, which the
  // caller reads as the hint being declined.
  return s->set("ilb", scope == TrailReuse::ALL ? 2 : 1);
}

bool Cadical::supportsInprobingControl() const
{
  return inprobing_control;
}

bool Cadical::disableInprobingInternal()
{
  // Configuration-window-only, like factor and ilb: the incremental
  // driver's retirement therefore rebuilds onto a fresh solver and
  // applies this there.
  return s->set("inprobing", 0);
}

bool Cadical::disableEliminationAndShrinkingInternal()
{
  // Incremental retirement is a heuristic; an explicit request to keep
  // elimination enabled survives it. Shrinking may still be retired.
  const bool a = options.elim != 1 && s->set("elim", 0);
  const bool b = s->set("shrink", 0);
  return a && b;
}

bool Cadical::disableLuckyPhasesInternal()
{
  return s->set("lucky", 0);
}

void Cadical::unsatAssumptions(const vec_literals& assumps,
                               std::vector<int>& out)
{
  // failed() answers per assumed literal, in CaDiCaL's external numbering
  // -- so the query literal travels through the factor translation exactly
  // as the assumption itself did.
  out.clear();
  for (int i = 0; i < assumps.size(); i++)
  {
    uint32_t var = assumps[i].x >> 1;
    uint32_t polarity = assumps[i].x & 1;
    if (factor_enabled)
      var = (uint32_t)ext_of_stp[var];
    if (s->failed(polarity ? -(int)var : (int)var))
      out.push_back(assumps[i].x);
  }
}

void Cadical::declarePendingVariables()
{
  if (factor_enabled && ext_of_stp.size() <= next_variable)
    declareNewVariables();
}

bool Cadical::preferDecisions(const std::vector<DecisionHint>& wanted)
{
#if defined(CADICAL_MAJOR) && CADICAL_MAJOR >= 3
  // Observing is only allowed on a variable inprocessing has not touched,
  // and only the first search is certain to find every variable untouched.
  if (searched || wanted.empty())
    return false;

  // CaDiCaL has one external-propagator slot. If the theory already holds it,
  // these stand down: the caller phases the hints instead, which is the same
  // fallback it takes on a backend that cannot decide at all.
  if (propagator_bridge)
    return false;

  // As for a phase hint: the observed variable has to be the one the
  // clauses use, which under factor is the declared translation.
  if (factor_enabled && ext_of_stp.size() <= next_variable)
    declareNewVariables();

  if (!hints)
  {
    hints.reset(new DecisionHints());
    s->connect_external_propagator(hints.get());
  }
  for (const DecisionHint& h : wanted)
  {
    assert(h.var >= 1 && h.var <= next_variable);
    uint32_t var = h.var;
    if (factor_enabled)
      var = (uint32_t)ext_of_stp[var];
    s->add_observed_var((int)var);
    hints->hint(h.value ? (int)var : -(int)var);
  }
  return true;
#else
  // The propagator interface this relies on -- batched assignment
  // notification, observed variables -- is the 3.x shape.
  (void)wanted;
  return false;
#endif
}

void Cadical::suggestPhase(uint32_t var, bool value)
{
  // No declareNewVariables() here, deliberately. Declaring can reach
  // CaDiCaL's declare_more_variables, which leaves the SATISFIED state and
  // resets the extension -- too much for an advisory hint to do. Nothing is
  // lost: every literal worth phasing has had a clause added and is
  // therefore already declared, and one that has not is guarded below.
  if (factor_enabled)
  {
    if (var >= ext_of_stp.size())
      return; // never declared: nothing to phase.
    var = (uint32_t)ext_of_stp[var];
  }
  s->phase(value ? (int)var : -(int)var);
}

// With factor enabled, external variables must be declared before use, and
// CaDiCaL chooses where each declared range lives so that it never overlaps
// the extension variables factor invents. Declaration is batched here
// (lazily, before clauses are added) rather than done in newVar because
// declare_more_variables destroys a satisfying assignment, and newVar can
// be called while the refinement loop is still reading the model. Callers
// check that a range is actually pending so the usual up-to-date clause path
// does not enter this comparatively large routine.
void Cadical::declareNewVariables()
{
#ifdef STP_CADICAL_HAS_FACTOR
  assert(factor_enabled);
  assert(ext_of_stp.size() <= next_variable);
  if (ext_of_stp.empty())
    ext_of_stp.push_back(0); // dummy: variables are 1-based
  while (ext_of_stp.size() <= next_variable)
  {
    const size_t gap = next_variable + 1 - ext_of_stp.size();
    const int newmax = s->declare_more_variables((int)gap);
    for (size_t i = gap; i >= 1; i--)
      ext_of_stp.push_back(newmax - (int)i + 1);
  }
#endif
}

bool Cadical::addClauseInternal(
    const vec_literals& ps) // Add a clause to the solver.
{
  if (factor_enabled && ext_of_stp.size() <= next_variable)
    declareNewVariables();
  for (int i=0; i < ps.size(); i++)
    {
      uint32_t var = ps[i].x >> 1;
      uint32_t polarity = ps[i].x & 1;
      if (factor_enabled)
        var = (uint32_t)ext_of_stp[var];
      s->add(polarity? -(int)var : (int)var);
    }
  s->add(0);
  // Report the current solver state, as the other backends do. CaDiCaL may
  // defer detecting a contradiction until the next solve.
  return okay();
}

uint8_t Cadical::modelValue(uint32_t x) const
{
  // val() is defined only in the SATISFIED state; report "false" rather
  // than aborting the process when a caller reads a model that the last
  // solve did not leave, so the read fails the caller's own check.
  if (s->state() != CaDiCaL::State::SATISFIED)
    return false_literal();
  if (factor_enabled)
    x = (x < ext_of_stp.size()) ? (uint32_t)ext_of_stp[x] : 0;
  if (x != 0 && s->val(x) > 0)
    return true_literal();
  else
    return false_literal();
}


// ---------------------------------------------------------------------------
// Theory propagation (IPASIR-UP).
// ---------------------------------------------------------------------------

int Cadical::externalOfStpVar(uint32_t var)
{
  if (!factor_enabled)
    return static_cast<int>(var);
  if (ext_of_stp.size() <= next_variable)
    declareNewVariables();
  return ext_of_stp[var];
}

bool Cadical::stpVarOfExternal(int external, uint32_t& var) const
{
  const int magnitude = external < 0 ? -external : external;
  if (magnitude <= 0)
    return false;
  if (!factor_enabled)
  {
    var = static_cast<uint32_t>(magnitude);
    return var <= next_variable;
  }
  const size_t index = static_cast<size_t>(magnitude);
  if (index >= stp_of_ext.size())
    return false;
  var = stp_of_ext[index];
  // Zero means "no STP variable lives here" -- a factoring extension
  // variable, which the theory never observes and never hears about.
  return var != 0;
}

bool Cadical::supportsDecisionPolarity() const
{
#if defined(STP_CADICAL_HAS_DECISION_POLARITY)
  return true;
#else
  return false;
#endif
}

// CaDiCaL only lets a *clean* variable become observed: one that no
// inprocessing has put on its extension stack. The theory's atoms are not
// known here -- they exist once a CNF does -- so there is nothing to freeze
// yet, and by the time connectTheoryPropagator() names them the solver may
// have run several searches. Under BV equality abstraction it does: the first
// CNFs carry none of the theory's atoms, the refinement rounds introduce
// them, and each round solves. So retire the techniques that can witness-mark
// a variable, for the rest of the query, and every later observe is legal.
//
// These are the six that push onto the extension stack in CaDiCaL 3.x:
// bounded variable elimination, blocked/covered/globally-blocked clause
// elimination, SCC decomposition with equivalent-literal substitution, and
// SAT sweeping. Congruence closure reaches substitution only through
// decompose, so it needs no switch of its own; probing, vivification and
// subsumption never touch the extension stack and stay enabled.
//
// Unlike the incremental driver's retirement in
// disableEliminationAndShrinkingInternal, this is not a heuristic an explicit
// --cadical-elim=1 may override: observing an unclean variable is a contract
// violation that aborts the process.
void Cadical::expectTheoryPropagator()
{
  if (theory_expected)
    return;
  theory_expected = true;
  for (const char* option :
       {"elim", "block", "cover", "condition", "decompose", "sweep"})
    s->set(option, 0);
}

bool Cadical::connectTheoryPropagator(
    SATSolver::TheoryPropagator* propagator,
    const std::vector<uint32_t>& observed)
{
  if (propagator == nullptr || propagator_bridge ||
      (propagator->wantsDecisionPolarity() && !supportsDecisionPolarity()))
    return false;
  if (factor_enabled && ext_of_stp.size() <= next_variable)
    declareNewVariables();

  // The decision hints may already hold the one external-propagator slot:
  // they are handed over while the first CNF is built, which is before the
  // atoms exist that bring the coordinator here. They are advisory and a
  // refusal here is not -- the coordinator treats one as fatal -- so the
  // theory takes the slot. What the hints observed stays observed, which
  // costs only a notification the theory discards: a variable that is not
  // one of its atoms is not in its map, and asserting it is a no-op.
  if (hints)
  {
    s->disconnect_external_propagator();
    hints.reset();
  }

  propagator_bridge.reset(new PropagatorBridge(*this, *propagator));
  s->connect_external_propagator(propagator_bridge.get());

  if (factor_enabled)
  {
    // Factoring numbers its extension variables among STP's, so an external
    // index exceeds its STP one by however many were made before it.
    size_t maximum_external = 0;
    for (uint32_t var = 1; var <= next_variable && var < ext_of_stp.size();
         ++var)
      maximum_external =
          std::max(maximum_external, static_cast<size_t>(ext_of_stp[var]));
    stp_of_ext.assign(maximum_external + 1, 0);
    for (uint32_t var = 1; var <= next_variable && var < ext_of_stp.size();
         ++var)
      stp_of_ext[static_cast<size_t>(ext_of_stp[var])] = var;
  }

  // Observing freezes the variable, so inprocessing will not eliminate an
  // atom the theory is reasoning about.
  propagator_bridge->reserveNotificationBuffer(observed.size());
  for (uint32_t var : observed)
    s->add_observed_var(externalOfStpVar(var));
#if defined(STP_CADICAL_HAS_DECISION_POLARITY)
  if (propagator->wantsDecisionPolarity())
    s->connect_decision_polarity_advisor(propagator_bridge.get());
#endif
  return true;
}

#if defined(STP_CADICAL_HAS_DECISION_POLARITY)
int Cadical::PropagatorBridge::advise_decision_polarity(int default_literal)
{
  // The backend supplied the variable, in external numbering (which may
  // differ under factoring). Returning zero preserves its default sign.
  uint32_t variable;
  if (theory.failed() ||
      !owner.stpVarOfExternal(std::abs(default_literal), variable))
    return 0;
  bool value = default_literal > 0;
  try
  {
    if (theory.decisionPolarity(variable, value))
      return value ? std::abs(default_literal) : -std::abs(default_literal);
  }
  catch (...)
  {
    // Advice has no semantic authority. A failed hint retains SAT's choice.
  }
  return 0;
}
#endif

void Cadical::disconnectTheoryPropagator()
{
  if (!propagator_bridge)
    return;
  s->disconnect_external_propagator();
  propagator_bridge.reset();
  stp_of_ext.clear();
}

bool Cadical::connectClauseExchange(ClauseExchange* target,
                                    const ExchangeSettings& settings)
{
#if defined(STP_CADICAL_HAS_CLAUSE_IMPORT)
  if (exchange)
  {
    // Connected only before the backend has searched (at its before-search
    // point), so the exchange replaced here has counted nothing.
    s->disconnect_learner();
    s->disconnect_clause_importer();
    exchange.reset();
  }
  if (!target)
    return true;
  if (factor_enabled && ext_of_stp.size() <= next_variable)
    declareNewVariables();
  exchange.reset(new Exchange(*target, settings, s->vars()));
  s->connect_learner(exchange.get());
  if (settings.import)
    s->connect_clause_importer(exchange.get());
  return true;
#else
  (void)target;
  (void)settings;
  return false;
#endif
}

SATSolver::ExchangeCounters Cadical::exchangeCounters() const
{
  ExchangeCounters out;
#if defined(STP_CADICAL_HAS_CLAUSE_IMPORT)
  if (!exchange)
    return out;
  const auto in = s->import_statistics();
  out.connected = true;
  out.variables = (uint64_t)exchange->variables;
  out.exported = exchange->exported;
  out.filtered = exchange->filtered;
  out.polls = (uint64_t)in.polls;
  out.imported = (uint64_t)in.clauses;
  out.units = (uint64_t)in.units;
  out.dropped = (uint64_t)in.dropped + exchange->skipped;
  out.satisfied = (uint64_t)in.satisfied;
  out.backtracks = (uint64_t)in.backtracks;
#endif
  return out;
}

bool Cadical::diversify(const Diversification& d)
{
#if defined(STP_CADICAL_HAS_CLAUSE_IMPORT)
  // Before the first solve only (a SearchPoint is, by construction): CaDiCaL
  // accepts stabilize-only search while it is configuring, and once a solve
  // has run, switching to it breaks its search-mode invariant.
  if (searched)
    return false;
  // Search state only: the configuration window closed with the first
  // clause, so everything here goes through the patch's post-load setters.
  if (d.mode == 1 && !s->set_search_option("stabilize", 0))
    return false;
  if (d.mode == 2 && !(s->set_search_option("stabilize", 1) &&
                       s->set_search_option("stabilizeonly", 1)))
    return false;
  s->diversify(d.seed, d.phase, d.shuffle);
  return true;
#else
  (void)d;
  return false;
#endif
}

bool Cadical::resetSearch()
{
  if (!supportsSearchReset() || propagator_bridge || hints ||
      next_variable > static_cast<uint32_t>(std::numeric_limits<int>::max()))
    return false;
  // CaDiCaL's documented copy preserves irredundant clauses, root units,
  // options, preprocessing flags and witness reconstruction. Redundant
  // learned clauses, activities, phases and assumptions are not cloned.
  // Keep STP's external-variable translation and the query-wide deadline.
  auto fresh = std::make_unique<CaDiCaL::Solver>();
  s->copy(*fresh);
  // A variable absent from the simplified clauses and reconstruction stack
  // can still be named by STP's model reader or a future refinement. Preserve
  // the allocated namespace even for these currently unconstrained atoms.
  const int variables = std::max(s->vars(), static_cast<int>(next_variable));
#if defined(CADICAL_MAJOR) && CADICAL_MAJOR >= 3
  fresh->resize(variables);
#else
  fresh->reserve(variables);
#endif
  delete s;
  s = fresh.release();
  return true;
}

void Cadical::PropagatorBridge::notify_assignment(const std::vector<int>& lits)
{
  if (theory.failed())
    return;
  translated.clear();
  for (int external : lits)
  {
    uint32_t var = 0;
    if (!owner.stpVarOfExternal(external, var))
      continue;
    SATSolver::Lit literal;
    literal.x = (var << 1) | (external < 0 ? 1u : 0u);
    translated.push_back(literal);
  }
  if (!translated.empty())
    theory.notifyAssigned(translated);
}

void Cadical::PropagatorBridge::notify_new_decision_level()
{
  if (theory.failed())
    return;
  theory.notifyNewLevel();
}

void Cadical::PropagatorBridge::notify_backtrack(size_t new_level)
{
  // A clause staged for the level we are leaving is no longer about the
  // current trail, so it goes with it.
  pending.clear();
  pending_index = 0;
  pending_active = false;
  if (theory.failed())
    return;
  theory.notifyBacktrack(new_level);
}

bool Cadical::PropagatorBridge::cb_check_found_model(
    const std::vector<int>& model)
{
  (void)model;
  // A failed theory cannot vouch for anything. Accepting here would let a
  // model out; the caller checks failed() and discards the verdict, and
  // saying true is what lets the solve return at all.
  if (theory.failed())
    return true;
  return theory.checkFoundModel();
}

bool Cadical::PropagatorBridge::cb_has_external_clause(bool& is_forgettable)
{
  // Every clause the theory hands over is a theory no-good: entailed by the
  // theory, not by the current trail, so it stays true for the rest of the
  // solve and must not be forgotten.
  is_forgettable = false;
  if (pending_active)
    return true;
  if (theory.failed())
    return false;
  pending.clear();
  pending_index = 0;
  if (!theory.takeClause(pending) || pending.empty())
    return false;
  pending_active = true;
  return true;
}

int Cadical::PropagatorBridge::cb_propagate()
{
  if (theory.failed())
    return 0;
  SATSolver::Lit literal;
  if (!theory.propagate(literal))
    return 0;
  const int external = owner.externalOfStpVar(literal.x >> 1);
  return (literal.x & 1u) ? -external : external;
}

int Cadical::PropagatorBridge::cb_add_reason_clause_lit(int propagated_lit)
{
  // CaDiCaL asks for one reason at a time, literal by literal, and the
  // clause must contain the propagated literal. A reason it cannot get
  // would be an empty clause -- a refutation -- so the theory keeps the
  // reason for every literal it hands out, and a lookup here cannot fail
  // short of the theory having failed, after which nothing it says counts.
  if (reason_for != propagated_lit)
  {
    reason.clear();
    reason_index = 0;
    reason_for = propagated_lit;
    uint32_t var = 0;
    SATSolver::Lit literal;
    if (theory.failed() || !owner.stpVarOfExternal(propagated_lit, var))
    {
      reason_for = 0;
      return 0;
    }
    literal.x = (var << 1) | (propagated_lit < 0 ? 1u : 0u);
    if (!theory.reasonFor(literal, reason))
    {
      reason.clear();
      reason_for = 0;
      return 0;
    }
  }
  if (reason_index == reason.size())
  {
    reason.clear();
    reason_index = 0;
    reason_for = 0;
    return 0; // terminator
  }
  const SATSolver::Lit literal = reason[reason_index++];
  const int external = owner.externalOfStpVar(literal.x >> 1);
  return (literal.x & 1u) ? -external : external;
}

int Cadical::PropagatorBridge::cb_add_external_clause_lit()
{
  if (!pending_active)
    return 0;
  if (pending_index == pending.size())
  {
    pending.clear();
    pending_index = 0;
    pending_active = false;
    return 0; // terminator
  }
  const SATSolver::Lit literal = pending[pending_index++];
  const uint32_t var = literal.x >> 1;
  const int external = owner.externalOfStpVar(var);
  return (literal.x & 1u) ? -external : external;
}

} //end namespace stp

void stp::Cadical::setSeed(uint64_t seed)
{
  s->set("seed", static_cast<int>(seed % 2000000000u));
}
