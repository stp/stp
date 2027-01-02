// The one reading of a logic name: which names STP decides, and what each
// switches on. set-logic, the `logic` option and the refusal wording all take
// their answer from it, so a name added anywhere is added here.

#include "stp/Util/LogicName.h"

#include <gtest/gtest.h>

#include <string>
#include <vector>

using namespace stp;

namespace
{
struct Expected
{
  const char* name;
  bool arrays, ax, uf, bv, fp, real;
};

// Every accepted name, written out: the theory letters are the specification.
const std::vector<Expected> accepted = {
    //                  arrays ax     uf     bv     fp     real
    {"QF_BV",           false, false, false, true,  false, false},
    {"QF_ABV",          true,  false, false, true,  false, false},
    {"QF_AX",           true,  true,  false, false, false, false},
    {"QF_UF",           false, false, true,  false, false, false},
    {"QF_UFBV",         false, false, true,  true,  false, false},
    {"QF_AUFBV",        true,  false, true,  true,  false, false},
    {"QF_LRA",          false, false, false, false, false, true},
    {"QF_UFLRA",        false, false, true,  false, false, true},
    {"QF_AUFLRA",       true,  false, true,  false, false, true},
    {"QF_FP",           false, false, false, false, true,  false},
    {"QF_BVFP",         false, false, false, true,  true,  false},
    {"QF_ABVFP",        true,  false, false, true,  true,  false},
    {"QF_UFFP",         false, false, true,  false, true,  false},
    {"QF_UFBVFP",       false, false, true,  true,  true,  false},
    {"QF_AUFBVFP",      true,  false, true,  true,  true,  false},
    {"QF_FPLRA",        false, false, false, false, true,  true},
    {"QF_BVFPLRA",      false, false, false, true,  true,  true},
    {"QF_ABVFPLRA",     true,  false, false, true,  true,  true},
    {"QF_UFFPLRA",      false, false, true,  false, true,  true},
    {"QF_UFBVFPLRA",    false, false, true,  true,  true,  true},
    {"QF_AUFBVFPLRA",   true,  false, true,  true,  true,  true},
    {"ALL",             true,  false, true,  true,  true,  true},
};

void expectSame(const LogicTheories& got, const LogicTheories& want,
                const std::string& name)
{
  EXPECT_EQ(got.known, want.known) << name;
  EXPECT_EQ(got.supported, want.supported) << name;
  EXPECT_EQ(got.arrays, want.arrays) << name;
  EXPECT_EQ(got.ax, want.ax) << name;
  EXPECT_EQ(got.uf, want.uf) << name;
  EXPECT_EQ(got.bv, want.bv) << name;
  EXPECT_EQ(got.fp, want.fp) << name;
  EXPECT_EQ(got.real, want.real) << name;
}
} // namespace

TEST(LogicName, AcceptedNamesSwitchOnTheirComponents)
{
  for (const Expected& e : accepted)
  {
    LogicTheories want;
    want.known = want.supported = true;
    want.arrays = e.arrays;
    want.ax = e.ax;
    want.uf = e.uf;
    want.bv = e.bv;
    want.fp = e.fp;
    want.real = e.real;
    expectSame(classifyLogic(e.name), want, e.name);
  }
}

TEST(LogicName, AliasesReadAsTheirCanonicalSpelling)
{
  EXPECT_EQ(canonicalLogicName("QF_UFABVFP"), "QF_AUFBVFP");
  EXPECT_EQ(canonicalLogicName("QF_UFABVFPLRA"), "QF_AUFBVFPLRA");
  EXPECT_EQ(canonicalLogicName("QF_ABV"), "QF_ABV");
  expectSame(classifyLogic("QF_UFABVFP"), classifyLogic("QF_AUFBVFP"),
             "QF_UFABVFP");
  expectSame(classifyLogic("QF_UFABVFPLRA"), classifyLogic("QF_AUFBVFPLRA"),
             "QF_UFABVFPLRA");
  EXPECT_TRUE(classifyLogic("QF_UFABVFP").arrays);
  EXPECT_TRUE(classifyLogic("QF_UFABVFPLRA").real);
}

// A logic SMT-LIB could name and STP does not decide: known, refused, and
// nothing switched on.
TEST(LogicName, UndecidedLogicsSwitchNothingOn)
{
  LogicTheories want;
  want.known = true;
  for (const char* name :
       {"QF_LIA", "QF_NIA", "QF_AUF", "QF_AUFLIA", "QF_BVLRA", "QF_UFBVLRA",
        "QF_ABVLRA", "QF_AUFBVLRA", "QF_ALRA", "QF_AFP", "QF_AUFFP",
        "QF_AXFP", "QF_ALL", "HO_ALL", "BV", "ABV", "UFBV", "AUFBV", "LRA",
        "QF_S", "QF_AUFBVDT", "QF_AUFBVFPLIRA", "HO_QF_BV"})
    expectSame(classifyLogic(name), want, name);
}

// Not a logic name at all. The components out of order are in this class:
// only the two aliases are excused from SMT-LIB's order.
TEST(LogicName, MisspeltNamesAreUnknown)
{
  const LogicTheories want;
  for (const char* name :
       {"", "QF_", "HO_", "QF_BVX", "qf_bv", "QF_BVUF", "QF_FPBV",
        "QF_UFFPBV", "QF_UFBVA", "QF_UFABV", "QF_UFAFP", "QF_UFALRA",
        "QF_ABVFP_LRA", "QF_BV_LRA", "NOSUCHLOGIC", "ALLX", "QF_UFABVFPX",
        "QF_BV ", " QF_BV", "QF_QF_BV"})
    expectSame(classifyLogic(name), want, name);
}
