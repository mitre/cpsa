
(herald "Existential DH exponent component goal"
  (algebra diffie-hellman))

(comment "CPSA 4.4.9")

(comment
  "All input read from tst/regressions/existential-component-dh.scm")

(defprotocol component-existential-dh diffie-hellman
  (defrole r (vars) (trace (send "hello")))
  (defgenrule neqRl_indx
    (forall ((x indx)) (implies (fact neq x x) (false))))
  (defgenrule neqRl_strd
    (forall ((x strd)) (implies (fact neq x x) (false))))
  (defgenrule neqRl_mesg
    (forall ((x mesg)) (implies (fact neq x x) (false)))))

(defskeleton component-existential-dh
  (vars)
  (defstrand r 1)
  (goals
    (forall ((z strd))
      (implies (p "r" z 1)
        (exists ((e expt)) (component e (cat (one) "right"))))))
  (traces ((send "hello")))
  (label 0)
  (realized)
  (shape)
  (satisfies yes)
  (maps ((0) ()))
  (origs))

(comment "Nothing left to do")
