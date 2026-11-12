
(herald "Sorted equality controls" (algebra basic))

(comment "CPSA 4.4.9")

(comment "All input read from tst/regressions/index-equality.scm")

(defprotocol index-equality-controls basic
  (defrole r (vars) (trace (send "hello")))
  (defgenrule neqRl_indx
    (forall ((x indx)) (implies (fact neq x x) (false))))
  (defgenrule neqRl_strd
    (forall ((x strd)) (implies (fact neq x x) (false))))
  (defgenrule neqRl_mesg
    (forall ((x mesg)) (implies (fact neq x x) (false)))))

(defskeleton index-equality-controls
  (vars)
  (defstrand r 1)
  (goals
    (forall ((z strd))
      (implies (p "r" z 1) (exists ((i indx)) (= i (idx 0))))))
  (traces ((send "hello")))
  (label 0)
  (realized)
  (shape)
  (satisfies yes)
  (maps ((0) ()))
  (origs))

(comment "Nothing left to do")

(defprotocol index-equality-controls basic
  (defrole r (vars) (trace (send "hello")))
  (defgenrule neqRl_indx
    (forall ((x indx)) (implies (fact neq x x) (false))))
  (defgenrule neqRl_strd
    (forall ((x strd)) (implies (fact neq x x) (false))))
  (defgenrule neqRl_mesg
    (forall ((x mesg)) (implies (fact neq x x) (false)))))

(defskeleton index-equality-controls
  (vars)
  (defstrand r 1)
  (goals
    (forall ((z strd))
      (implies (p "r" z 1)
        (exists ((m mesg)) (= m "ordinary-message")))))
  (traces ((send "hello")))
  (label 1)
  (realized)
  (shape)
  (satisfies yes)
  (maps ((0) ()))
  (origs))

(comment "Nothing left to do")
