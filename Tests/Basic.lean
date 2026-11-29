import NaturalNumbers.Basic

open MyNat

#eval (4 : MyNat)
#check (4 : MyNat)
#reduce (4 : MyNat)

-- Test proof
example : (1 : MyNat) = succ zero := by
  rfl
