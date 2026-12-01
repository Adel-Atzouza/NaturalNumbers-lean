import NaturalNumbers.Addition

namespace MyNat

def mul (a b : MyNat) : MyNat :=
  match b with
  | zero => zero
  | succ b => mul a b + a

instance : Mul MyNat where
  mul := mul


-- Theorems for Natural Number Game

theorem mul_zero (a : MyNat) : a * 0 = 0 := by
  rw [zero_eq_zero]
  rfl

theorem mul_succ (a b : MyNat) : a * succ b = a * b + a := by
  rfl

theorem mul_one (a : MyNat) : a * 1 = a := by
  rw [one_eq_succ_zero]
  rw [mul_succ, mul_zero]
  rw [zero_add]

theorem zero_mul (a : MyNat) : 0 * a = 0 := by
  induction a with
  | zero =>
    rw [zero_eq_zero]
    rfl
  | succ h hd =>
    rw [mul_succ]
    rw [hd]
    rw [add_zero]

theorem succ_mul (a b : MyNat) : succ a * b = a * b + b := by
  induction b with
  | zero =>
    rw [← zero_eq_zero]
    rw [add_zero]
    repeat rw [mul_zero]
  | succ h hd =>
    repeat rw [mul_succ]
    rw [hd]
    repeat rw [add_succ]
    repeat rw [add_assoc]
    rw [add_comm a h]

theorem mul_comm (a b : MyNat) : a * b = b * a := by
  induction b with
  | zero =>
    rw [← zero_eq_zero]
    rw [mul_zero, zero_mul]
  | succ h hd =>
    rw [succ_mul, mul_succ]
    rw [hd]

theorem one_mul (a : MyNat) : 1 * a = a := by
  rw [mul_comm]
  rw [mul_one]

theorem two_mul (a : MyNat) : 2 * a = a + a := by
  rw [two_eq_succ_one]
  rw [succ_mul]
  rw [one_mul]

theorem mul_add (a b c : MyNat) : a * (b + c) = a * b + a * c := by
  induction c with
  | zero =>
    rw [← zero_eq_zero]
    rw [mul_zero]
    repeat rw [add_zero]
  | succ h hd =>
    rw [add_succ]
    repeat rw [mul_succ]
    rw [hd]
    rw [add_assoc]

theorem add_mul (a b c : MyNat) : (a + b) * c = a * c + b * c := by
  rw [mul_comm]
  rw [mul_add]
  rw [mul_comm c a]
  rw [mul_comm c b]

theorem mul_assoc (a b c : MyNat) : a * b * c = a * (b * c) := by
  induction c with
  | zero =>
    rw [← zero_eq_zero]
    simp only [mul_zero]
  | succ h hd =>
    repeat rw [mul_succ]
    rw [mul_add]
    rw [hd]
    

attribute [irreducible] MyNat.mul

end MyNat
