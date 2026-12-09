import A374242Unit

-- Run with: lake env lean Verify.lean
-- Expected: each theorem depends only on [propext, Classical.choice, Quot.sound] (no sorryAx).
#print axioms OddFold.family
#print axioms OddFold.unit_of_not_two_pow
#check @OddFold.family
#check @OddFold.unit_of_not_two_pow
