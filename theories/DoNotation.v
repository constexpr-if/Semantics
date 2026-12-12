Declare Custom Entry do_block.
Notation "'doM' B" := B (
  at level 200,
  B custom do_block at level 200,
  no associativity).

Reserved Notation "';' x '<-' e B" (
  in custom do_block at level 200,
  x pattern,
  e constr at level 100,
  B custom do_block at level 200,
  right associativity).

Notation "';' '-->' e" := e (
  in custom do_block at level 200,
  e constr at level 100).
