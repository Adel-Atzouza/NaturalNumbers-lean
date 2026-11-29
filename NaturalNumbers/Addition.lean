import NaturalNumbers.Basic

namespace MyNat

def add (a b : MyNat) : MyNat :=
  match b with
  | zero => a
  | succ b => succ (add a b)

instance : Add MyNat where
  add := add


-- Theorems for Natural Number Game
theorem add_zero (a : MyNat) : a + 0 = a := by
  rw [zero_eq_zero]
  rfl

theorem add_succ (a b : MyNat) : a + succ b = succ (a + b) := by
  rfl

theorem succ_eq_add_one (a : MyNat) : succ a = a + 1 := by
  rw [one_eq_succ_zero]
  rw [add_succ]
  rw [add_zero]

attribute [irreducible] MyNat.add

end MyNat
