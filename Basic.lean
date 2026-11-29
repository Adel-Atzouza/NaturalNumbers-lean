inductive MyNat where
  | zero : MyNat
  | succ : MyNat → MyNat

namespace MyNat

def ofNat (n : Nat) : MyNat :=
  match n with
  | 0 => zero
  | Nat.succ n => succ (ofNat n)

instance (n : Nat) OfNat MyNat n where
  ofNat := MyNat.ofNat n

end MyNat
