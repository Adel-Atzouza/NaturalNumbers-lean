import NaturalNumbers.Basic

namespace MyNat

def add (a b : MyNat) : MyNat :=
  match b with
  | zero => a
  | succ b => succ (add a b)

instance : Add MyNat where
  add := add


-- Theorems for Natural Number Game

theorem add_succ (a b : MyNat) : a + succ b = succ (a + b) := by
  rfl

theorem add_zero (a : MyNat) : a + 0 = a := by
  rw [zero_eq_zero]
  rfl

theorem zero_add (a : MyNat) : 0 + a = a := by
  induction a with
  | zero => 
    rw [zero_eq_zero]
    rfl
  | succ h hd =>
    rw [add_succ]
    rw [hd]

theorem succ_add (a b : MyNat) : succ a + b = succ (a + b) := by
  induction b with
  | zero =>
    rw [← zero_eq_zero]
    repeat rw [add_zero]
  | succ h hd =>
    repeat rw [add_succ]
    rw [hd]

theorem succ_eq_add_one (a : MyNat) : succ a = a + 1 := by
  rw [one_eq_succ_zero]
  rw [add_succ]
  rw [add_zero]

theorem add_comm (a b : MyNat) : a + b = b + a := by
  induction b with
  | zero =>
    rw [← zero_eq_zero]
    rw [add_zero, zero_add]
  | succ h hd =>
    rw [add_succ, succ_add]
    rw [hd]

theorem add_assoc (a b c : MyNat) : a + b + c = a + (b + c) := by
  induction c with
    | zero =>
      rw [← zero_eq_zero]
      repeat rw [add_zero]
    | succ h hd =>
      repeat rw [add_succ]
      rw [hd]

theorem add_right_comm (a b c : MyNat) : a + b + c = a + c + b := by
  repeat rw [add_assoc]
  rw [add_comm c]

attribute [irreducible] MyNat.add

end MyNat
