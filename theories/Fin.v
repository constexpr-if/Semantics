From Stdlib Require Import
  Utf8.

Variant inc (T : Type) : Type :=
| incZ
| incS (x : T).
Arguments incZ {T}.
Arguments incS {T}.

Declare Scope inc_scope.
Delimit Scope inc_scope with inc.
Bind Scope inc_scope with inc.
#[warnings="-via-type-mismatch"]
Number Notation inc Nat.of_num_uint Nat.to_num_uint
  (via nat mapping [[incZ] => O, [incS] => S]) : inc_scope.

Fixpoint Fin (n : nat) : Set :=
  match n with
  | 0 => Empty_set
  | S n => inc (Fin n)
  end.
