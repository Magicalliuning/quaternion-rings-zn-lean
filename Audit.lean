module

import Solution

/-!
# Axiom Audit for `QuaternionRingsZn`

Verifies that all five advertised theorems in `Solution.lean` depend strictly on Lean's three
standard foundational axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorryAx`.
-/

/-- info: 'QuaternionRingsZn.thm_multiplicative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms QuaternionRingsZn.thm_multiplicative

/-- info: 'QuaternionRingsZn.thm_isometry_criterion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms QuaternionRingsZn.thm_isometry_criterion

/-- info: 'QuaternionRingsZn.thm_two_pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms QuaternionRingsZn.thm_two_pow

/-- info: 'QuaternionRingsZn.thm_odd_prime_pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms QuaternionRingsZn.thm_odd_prime_pow

/-- info: 'QuaternionRingsZn.thm_main' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms QuaternionRingsZn.thm_main
