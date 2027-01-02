#ifndef STP_UTIL_LOGICNAME_H
#define STP_UTIL_LOGICNAME_H

#include <cstddef>
#include <string>
#include <string_view>

namespace stp
{

// What an SMT-LIB logic name says, read once. Every capability a logic
// switches on (keywords, UF, declared sorts, array equality) is decided from
// this; only measured policies tied to one fragment compare the name itself.
struct LogicTheories
{
  // Spelled as SMT-LIB spells a logic, or one of STP's aliases.
  bool known = false;
  // One of the logics STP decides. The theory flags are set only then.
  bool supported = false;
  bool arrays = false; // A, AX or ALL: select, store and array equality
  bool ax = false;     // AX: declared sorts without uninterpreted functions
  bool uf = false;
  bool bv = false;
  bool fp = false;
  bool real = false;
};

// The spelling STP shipped first for two logics; SMT-LIB orders the letters
// A, UF, BV, FP. An alias is an exception, so the scan below stays ordered.
inline std::string_view canonicalLogicName(std::string_view name)
{
  if (name == "QF_UFABVFP")
    return "QF_AUFBVFP";
  if (name == "QF_UFABVFPLRA")
    return "QF_AUFBVFPLRA";
  return name;
}

inline LogicTheories classifyLogic(std::string_view written)
{
  const std::string_view name = canonicalLogicName(written);
  std::size_t at = 0;
  const auto consume = [&](std::string_view part) {
    if (name.compare(at, part.size(), part) != 0)
      return false;
    at += part.size();
    return true;
  };

  LogicTheories scanned;
  consume("HO_");
  consume("QF_");
  const std::size_t afterPrefixes = at;
  bool all = false;
  bool linearReal = false;
  if (consume("ALL"))
    all = true;
  else
  {
    // AX first: it is a name in its own right, not A followed by X.
    scanned.ax = consume("AX");
    scanned.arrays = scanned.ax || consume("A");
    scanned.uf = consume("UF");
    scanned.bv = consume("BV");
    scanned.fp = consume("FP");
    consume("DT");
    consume("FF");
    consume("S");
    // Longest first: the mixed fragments begin as the single-sort ones do.
    static constexpr std::string_view arithmetics[] = {
        "LIRA", "NIRA", "LIA", "LRA", "NIA", "NRA", "IDL", "RDL"};
    for (const std::string_view fragment : arithmetics)
      if (consume(fragment))
      {
        linearReal = fragment == "LRA";
        break;
      }
  }
  scanned.real = linearReal;

  LogicTheories result;
  // At least one theory and nothing left over: "QF_" names nothing, and
  // "QF_BVX" is not "QF_BV".
  result.known = at > afterPrefixes && at == name.size();
  if (!result.known)
    return result;

  // Acceptance is a list: the components do not decide it (QF_AUFLRA is
  // decided, QF_ABVLRA is not).
  static constexpr std::string_view decided[] = {
      "QF_BV",      "QF_ABV",      "QF_AX",        "QF_UF",
      "QF_UFBV",    "QF_AUFBV",    "QF_LRA",       "QF_UFLRA",
      "QF_AUFLRA",  "QF_FP",       "QF_BVFP",      "QF_ABVFP",
      "QF_UFFP",    "QF_UFBVFP",   "QF_AUFBVFP",   "QF_FPLRA",
      "QF_BVFPLRA", "QF_ABVFPLRA", "QF_UFFPLRA",   "QF_UFBVFPLRA",
      "QF_AUFBVFPLRA"};
  if (all)
  {
    // ALL alone: STP has no quantifiers, and SMT-LIB has no QF_ALL.
    if (name != "ALL")
      return result;
    result.supported = result.arrays = result.uf = result.bv = result.fp =
        result.real = true;
    return result;
  }
  for (const std::string_view candidate : decided)
    if (name == candidate)
    {
      scanned.known = scanned.supported = true;
      return scanned;
    }
  return result;
}

// The logics classifyLogic() reports as supported, as a refusal reads them
// out. The aliases are absent on purpose: a reader of a refusal is looking
// for a fragment STP has, not for a second spelling of one.
inline const char* supportedLogicsPhrase()
{
  return "ALL (the supported quantifier-free fragments), QF_BV, QF_ABV, "
         "QF_AX, QF_UF, QF_UFBV, QF_AUFBV, QF_LRA, QF_UFLRA, "
         "QF_AUFLRA, the floating-point logics QF_FP, QF_BVFP, QF_ABVFP, "
         "QF_UFFP, QF_UFBVFP, QF_AUFBVFP, and their LRA variants";
}

} // namespace stp

#endif
