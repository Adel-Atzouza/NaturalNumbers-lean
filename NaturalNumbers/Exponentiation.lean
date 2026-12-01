import NaturalNumbers.Multiplication

namespace MyNat

def pow (a b : MyNat) : MyNat :=
  match b with
  | zero => 1
  | succ b => pow a b * a

instance : Pow MyNat MyNat where
  pow := pow

#eval pow 2 3
#eval 2 ^ 3

end MyNat
