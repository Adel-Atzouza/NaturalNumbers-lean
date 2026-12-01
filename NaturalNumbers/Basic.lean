inductive MyNat where
  | zero : MyNat
  | succ : MyNat → MyNat

namespace MyNat

def ofNat (n : Nat) : MyNat :=
  match n with
  | 0 => zero
  | Nat.succ n => succ (ofNat n)

instance (n : Nat) : OfNat MyNat n where
  ofNat := MyNat.ofNat n

def toNat (n : MyNat) : Nat :=
  match n with
  | zero => 0
  | succ n => Nat.succ (toNat n)

instance : Repr MyNat where
  reprPrec n _ := repr (toNat n)

-- Theorems for the Natural Number Game
theorem zero_eq_zero : (0 : MyNat) = zero := by
  rfl

theorem one_eq_succ_zero : (1 : MyNat) = succ 0 := by
  rfl

theorem two_eq_succ_one : (2 : MyNat) = succ 1 := by
  rfl

theorem three_eq_succ_two : (3 : MyNat) = succ 2 := by
  rfl

theorem four_eq_succ_three : (4 : MyNat) = succ 3 := by
  rfl

attribute [irreducible] MyNat.ofNat

end MyNat
