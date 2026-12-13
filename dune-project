(lang dune 3.21)

(using rocq 0.11)

(generate_opam_files true)

(package
 (name semantics)
 (depends
  (rocq-core (and (>= 9.1) (< 9.2)))
  (rocq-stdlib (>= 9.0))
  (coq-paco (>= 4.2.3))))
