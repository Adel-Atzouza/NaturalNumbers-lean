import NaturalNumbers.Addition

namespace MyNat

def mul (a b : MyNat) : MyNat :=
  match b with
  | zero => a
  | succ b => mul a b + a

instance : Mul MyNat where
  mul := mul

attribute [irreducible] MyNat.mul

end MyNat
