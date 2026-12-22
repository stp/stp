/********************************************************************
 * AUTHORS: Andrew Teylu
 *
 * BEGIN DATE: September, 2026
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

// engine-failure.cpp -- an engine failure under the 3.x API. The
// engine's FatalError throws stp::EngineFatal inside an engine scope (and
// ends the process outside one, as it always did); the API's hubs turn the
// exception into INTERNAL and poison the manager, so that every later call
// on it, its solvers, models and terms is refused with STATE. An engine
// failure on valid input is a defect, and each one found has its regression
// test beside its fix (a model read after the incremental driver engaged
// over arrays and a function: models.cpp; a folded array-equality operand:
// const-arrays.cpp). A defect is nothing to rely on to reach the seam, so it
// is exercised here through the API's internal header.

#define STP_API_INTERNAL 1
#include "../../../lib/Api/Internal.h"
#include "../../../lib/Api/c/stp_c_internal.h"
#include "stp/UninterpretedFunctions/UFRefinement.h"

#include <gtest/gtest.h>

#include <functional>
#include <new>
#include <optional>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

using namespace stp::api;

namespace
{

TEST(EngineFailure, fatal_error_throws_only_inside_an_engine_scope)
{
  EXPECT_FALSE(stp::FatalErrorThrows());
  {
    detail::EngineScope scope;
    EXPECT_TRUE(stp::FatalErrorThrows());
    EXPECT_THROW(stp::FatalError("simulated engine failure"), stp::EngineFatal);
    {
      detail::EngineScope nested; // nests, and restores what it found
      EXPECT_TRUE(stp::FatalErrorThrows());
    }
    EXPECT_TRUE(stp::FatalErrorThrows());
  }
  EXPECT_FALSE(stp::FatalErrorThrows());

  // the overload that takes a node puts the node in the message, since some
  // callers hand it an empty text
  TermManager tm;
  try
  {
    detail::EngineScope scope;
    stp::FatalError("with a node", detail::node_of(tm.mk_bv(8, 5)), 0);
    FAIL() << "no throw";
  }
  catch (const stp::EngineFatal& e)
  {
    EXPECT_NE(std::string(e.what()).find("with a node"), std::string::npos) << e.what();
  }
}

TEST(EngineFailure, an_engine_failure_is_internal_and_poisons_the_manager)
{
  TermManager tm;
  const Term x = tm.declare("x", tm.mk_bv_sort(8));
  const Term f = tm.declare("f", tm.mk_fp32_sort());
  const Term rtz = tm.mk_rm(RoundingMode::RTZ);
  const Term b = x == 1;
  const Term arr = tm.declare("arr", tm.mk_array_sort(tm.mk_bv_sort(8), tm.mk_bv_sort(8)));
  const Term g = tm.declare("g", tm.mk_fun_sort({tm.mk_bv_sort(8)}, tm.mk_bv_sort(8)));
  const Term zero = tm.mk_bv(8, 0);
  Solver s(tm);
  s.add(x == 1);
  s.add(arr[zero] == x);
  s.add(g(x) == x);
  ASSERT_TRUE(s.check_sat().is_sat());
  const Model m = s.model();
  const ArrayValue av = m.array_value(arr);
  const FunctionValue fv = m.function_value(g);

  bool caught = false;
  try
  {
    detail::engine_call(tm.impl(), "EngineFailure",
                        [] { stp::FatalError("simulated engine failure"); });
  }
  catch (const Error& e)
  {
    caught = true;
    EXPECT_EQ(e.code(), ErrorCode::INTERNAL);
    EXPECT_NE(std::string(e.what()).find("simulated engine failure"), std::string::npos) << e.what();
    EXPECT_NE(std::string(e.what()).find("poisoned"), std::string::npos) << e.what();
  }
  ASSERT_TRUE(caught);

  // every later call is refused with STATE naming the failure: the manager,
  // a term, the solver, the model
  const std::vector<std::function<void()>> later{
      [&] { (void)tm.mk_bv_sort(16); },
      [&] { (void)tm.declare("y", tm.mk_bv_sort(8)); },
      [&] { (void)(x + 1); },
      [&] { (void)x.str(); },
      [&] { s.add(x == 2); },
      [&] { (void)s.check_sat(); },
      [&] { (void)m.value(x); },
      // the constructors that reach the engine before a manager check of
      // their own, which built on the poisoned manager
      [&] { (void)fp_to_ubv(8, rtz, f); },
      [&] { (void)fp_to_sbv(8, rtz, f); },
      [&] { (void)fp_add(RoundingMode::RNE, f, f); },
      [&] { (void)bit(x, 0); },
      [&] { (void)bool_to_bv1(b); },
      // the values a model handed out before the failure
      [&] { (void)av.entries(); },
      [&] { (void)av.at(zero); },
      [&] { (void)av.default_value(); },
      [&] { (void)av.as_term(); },
      [&] { (void)fv.entries(); },
      [&] { (void)fv.apply({zero}); },
      [&] { (void)fv.else_value(); },
  };
  for (const auto& call : later)
  {
    try
    {
      call();
      FAIL() << "a call on the poisoned manager succeeded";
    }
    catch (const Error& e)
    {
      EXPECT_EQ(e.code(), ErrorCode::STATE) << e.what();
      EXPECT_NE(std::string(e.what()).find("simulated engine failure"), std::string::npos) << e.what();
    }
  }

  // another manager is untouched
  TermManager fresh;
  Solver t(fresh);
  t.add(fresh.declare("z", fresh.mk_bv_sort(4)) == 3);
  EXPECT_TRUE(t.check_sat().is_sat());
}

// The C layer answers some reads itself: a model copy, the indexed views it
// builds at the first read, a solver's last reason. Those reach no C++ method
// to refuse them, and answered on a poisoned manager while the same read on a
// handle whose view was not yet built was refused (#1390).
TEST(EngineFailure, the_c_layer_refuses_the_reads_it_answers_itself)
{
  stp_tm tm = stp_tm_new(nullptr);
  stp_sort bv8 = stp_mk_bv_sort(tm, 8);
  stp_term x = stp_declare(tm, "x", bv8);
  stp_term zero = stp_mk_bv_uint64(tm, 8, 0);
  stp_term arr = stp_declare(tm, "arr", stp_mk_array_sort(tm, bv8, bv8));
  stp_term g = stp_declare(tm, "g", stp_mk_fun_sort(tm, 1, &bv8, bv8));
  stp_term a = stp_declare(tm, "a", stp_mk_bool_sort(tm));
  stp_result res;

  stp_solver s = stp_solver_new(tm, nullptr);
  ASSERT_EQ(stp_solver_assert(s, stp_eq(tm, x, stp_mk_bv_uint64(tm, 8, 1))), STP_OK);
  ASSERT_EQ(stp_solver_assert(s, stp_eq(tm, stp_select(tm, arr, zero), x)), STP_OK);
  ASSERT_EQ(stp_solver_assert(s, stp_eq(tm, stp_apply(tm, g, x), x)), STP_OK);
  ASSERT_EQ(stp_solver_check_sat(s, &res), STP_OK);
  ASSERT_EQ(res.kind, STP_SAT);
  stp_model m = stp_solver_model(s);
  ASSERT_NE(m, nullptr);
  stp_array_value av = stp_model_array_value(m, arr);
  stp_fun_value fv = stp_model_fun_value(m, g);
  ASSERT_NE(av, nullptr);
  ASSERT_NE(fv, nullptr);

  stp_solver u = stp_solver_new(tm, nullptr);
  ASSERT_EQ(stp_solver_assert(u, stp_not(tm, a)), STP_OK);
  ASSERT_EQ(stp_solver_check_sat_assuming(u, 1, &a, &res), STP_OK);
  ASSERT_EQ(res.kind, STP_UNSAT);

  // build each view, so that it is there to answer from
  ASSERT_EQ(stp_model_num_symbols(m), 3u);
  ASSERT_EQ(stp_solver_num_assertions(s), 3u);
  ASSERT_EQ(stp_solver_num_unsat_assumptions(u), 1u);
  ASSERT_EQ(stp_tm_error(tm), nullptr);

  EXPECT_THROW(detail::engine_call(stp::api::capi::cm_of(tm)->impl, "EngineFailure",
                                   [] { stp::FatalError("simulated engine failure"); }),
               Error);

  const auto refused = [&](const char* what, bool answered) {
    EXPECT_FALSE(answered) << what;
    const stp_error* e = stp_tm_error(tm);
    ASSERT_NE(e, nullptr) << what;
    EXPECT_EQ(e->code, STP_ERR_STATE) << what;
    EXPECT_NE(std::string(e->message).find("simulated engine failure"), std::string::npos)
        << what << ": " << e->message;
    stp_tm_clear_error(tm);
  };
  char* text = nullptr;
  refused("stp_model_copy", stp_model_copy(m) != nullptr);
  refused("stp_model_num_symbols", stp_model_num_symbols(m) != 0);
  refused("stp_model_symbol", stp_model_symbol(m, 0) != nullptr);
  refused("stp_model_in_core", stp_model_in_core(m, x));
  refused("stp_model_to_smt2", (text = stp_model_to_smt2(m)) != nullptr);
  refused("stp_array_value_size", stp_array_value_size(av) != 0);
  refused("stp_fun_value_arity", stp_fun_value_arity(fv) != 0);
  refused("stp_solver_num_assertions", stp_solver_num_assertions(s) != 0);
  refused("stp_solver_assertion", stp_solver_assertion(s, 0) != nullptr);
  refused("stp_solver_num_unsat_assumptions", stp_solver_num_unsat_assumptions(u) != 0);
  refused("stp_solver_unsat_assumption", stp_solver_unsat_assumption(u, 0) != nullptr);
  refused("stp_solver_last_reason_message", (text = stp_solver_last_reason_message(s)) != nullptr);
  stp_free(text);

  // releasing is not refused
  stp_fun_value_release(fv);
  stp_array_value_release(av);
  stp_model_release(m);
  stp_solver_delete(u);
  stp_solver_delete(s);
  stp_tm_release_all(tm);
  stp_tm_release(tm);
}

// A sat model gives a function a default interpretation only when the solve
// had no application of it. With applications lowered and nothing certified
// the defaults would be an unchecked guess (#1284): an engine failure, forced
// here by withdrawing the certificate behind the solver's back.
TEST(EngineFailure, a_sat_model_with_uncertified_applications_is_an_engine_failure)
{
  TermManager tm;
  Options o;
  o.set_bool("produce-models", true);
  Solver s(tm, o);
  const Term f = tm.declare("f", tm.mk_fun_sort({tm.mk_bv_sort(8)}, tm.mk_bv_sort(8)));
  const Term x = tm.declare("x", tm.mk_bv_sort(8));
  const Term y = tm.declare("y", tm.mk_bv_sort(8));
  s.add(bvult(f(x), f(y)));
  ASSERT_TRUE(s.check_sat().is_sat());
  stp::UFTheoryAdapter* adapter = s.impl()->stp->Ctr_Example->getUFTheoryAdapter();
  ASSERT_NE(adapter, nullptr);
  ASSERT_TRUE(adapter->hasCertifiedModel());
  adapter->invalidateCertifiedModel();

  try
  {
    (void)s.model();
    FAIL() << "a model with default interpretations was published";
  }
  catch (const Error& e)
  {
    EXPECT_EQ(e.code(), ErrorCode::INTERNAL) << e.what();
    EXPECT_NE(std::string(e.what()).find("certified no interpretation"), std::string::npos)
        << e.what();
  }
  // poisoned, not left to fail the same way at every later call
  for (const std::function<void()>& later : std::vector<std::function<void()>>{
           [&] { s.push(); }, [&] { (void)s.check_sat(); }, [&] { (void)tm.mk_bv_sort(16); }})
  {
    try
    {
      later();
      FAIL() << "a call on the poisoned manager succeeded";
    }
    catch (const Error& e)
    {
      EXPECT_EQ(e.code(), ErrorCode::STATE) << e.what();
    }
  }
}

// A candidate after unknown has certified nothing by design: it takes the
// defaults, and the guard above leaves it alone. The search is stopped
// between two rounds of function refinement: the first candidate has x = y
// against f(x) != f(y), and telling them apart means factoring.
TEST(EngineFailure, a_candidate_after_unknown_takes_default_interpretations)
{
  TermManager tm;
  Options o;
  o.set_bool("produce-models", true);
  Solver s(tm, o);
  const Sort bv = tm.mk_bv_sort(64);
  const Term f = tm.declare("f", tm.mk_fun_sort({bv}, bv));
  const Term x = tm.declare("x", bv);
  const Term y = tm.declare("y", bv);
  const Term a = tm.declare("a", bv);
  const Term b = tm.declare("b", bv);
  const Term one = tm.mk_bv(64, 1);
  const Term half = tm.mk_bv(64, std::uint64_t(1) << 32);
  s.add(f(x) != f(y));
  s.add(implies(x != y, a * b == tm.mk_bv(64, 0xC96B1A6F3A1E5C1Dull) && bvugt(a, one) &&
                            bvugt(b, one) && bvult(a, half) && bvult(b, half)));
  CheckBudget budget;
  budget.conflicts = 50;
  const Result r = s.check_sat({}, budget);
  ASSERT_TRUE(r.is_unknown()) << r.str();
  const stp::UFTheoryAdapter* adapter = s.impl()->stp->Ctr_Example->getUFTheoryAdapter();
  ASSERT_NE(adapter, nullptr);
  ASSERT_FALSE(adapter->hasCertifiedModel());
  ASSERT_TRUE(s.candidate_model().has_value());
  const FunctionValue fv = s.candidate_model()->function_value(f);
  EXPECT_TRUE(fv.entries().empty());
  EXPECT_TRUE(fv.else_value().same_as(tm.mk_bv(64, 0)));
  EXPECT_EQ(tm.mk_bv_sort(16).bv_size(), 16u); // not poisoned
}

// Anything else the engine throws unwinds through it as a failure does, and
// is one: INTERNAL, or RESOURCE for std::bad_alloc, with the manager
// poisoned. The API's own refusals raised inside an engine call pass through
// as they are.
TEST(EngineFailure, a_foreign_exception_is_an_engine_failure)
{
  const auto error_of = [](TermManager& tm, const std::function<void()>& engine_work) {
    try
    {
      detail::engine_call(tm.impl(), "EngineFailure", engine_work);
    }
    catch (const Error& e)
    {
      return std::make_pair(std::optional<ErrorCode>(e.code()), std::string(e.what()));
    }
    return std::make_pair(std::optional<ErrorCode>(), std::string("no error"));
  };
  {
    TermManager tm;
    const auto [code, what] =
        error_of(tm, [] { throw std::invalid_argument("simulated foreign failure"); });
    EXPECT_EQ(code, ErrorCode::INTERNAL);
    EXPECT_NE(what.find("simulated foreign failure"), std::string::npos) << what;
    try
    {
      (void)tm.mk_bv_sort(16);
      FAIL() << "a call on the poisoned manager succeeded";
    }
    catch (const Error& e)
    {
      EXPECT_EQ(e.code(), ErrorCode::STATE) << e.what();
    }
  }
  {
    TermManager tm;
    const auto [code, what] = error_of(tm, [] { throw std::bad_alloc(); });
    EXPECT_EQ(code, ErrorCode::RESOURCE) << what;
    EXPECT_THROW((void)tm.mk_bv_sort(16), Error);
  }
  {
    TermManager tm;
    const auto [code, what] = error_of(tm, [&tm] { (void)tm.mk_bv_sort(0); });
    EXPECT_EQ(code, ErrorCode::INVALID_ARGUMENT) << what;
    EXPECT_EQ(tm.mk_bv_sort(16).bv_size(), 16u); // not poisoned
  }
}

// An exception thrown by a terminator unwinds through the engine: whatever it
// is, the check is an engine failure -- INTERNAL, or RESOURCE for
// std::bad_alloc -- and the manager is poisoned, as for any exception that
// unwinds through the engine. The check used to answer unknown (incomplete)
// with the manager usable, and an exception that is not a std::exception
// left check_sat as it was thrown.
TEST(EngineFailure, an_exception_through_a_check_is_an_engine_failure)
{
  struct Throwing : Terminator
  {
    std::function<void()> thrower;
    int polls = 0;
    bool terminate() override
    {
      if (++polls == 10)
        thrower();
      return false;
    }
  };
  const std::vector<std::pair<ErrorCode, std::function<void()>>> cases{
      {ErrorCode::RESOURCE, [] { throw std::bad_alloc(); }},
      {ErrorCode::INTERNAL, [] { throw std::runtime_error("a callback failed"); }},
      {ErrorCode::INTERNAL, [] { throw 42; }},
  };
  for (const auto& c : cases)
  {
    TermManager tm;
    Solver s(tm);
    // a 24-bit factoring that polls the terminator some hundred times
    const Term x = tm.declare("x", tm.mk_bv_sort(24)), y = tm.declare("y", tm.mk_bv_sort(24));
    s.add(x * y == tm.mk_bv(24, (1u << 23) - 1));
    s.add(bvugt(x, tm.mk_bv(24, 1)));
    s.add(bvugt(y, tm.mk_bv(24, 1)));
    s.add(bvult(x, tm.mk_bv(24, 1u << 12)));
    s.add(bvult(y, tm.mk_bv(24, 1u << 12)));
    Throwing t;
    t.thrower = c.second;
    s.set_terminator(&t);
    try
    {
      (void)s.check_sat();
      FAIL() << "the check answered";
    }
    catch (const Error& e)
    {
      EXPECT_EQ(e.code(), c.first) << e.what();
    }
    try
    {
      (void)tm.mk_bv(8, 1);
      FAIL() << "the manager is usable";
    }
    catch (const Error& e)
    {
      EXPECT_EQ(e.code(), ErrorCode::STATE) << e.what();
    }
  }
}

} // namespace
