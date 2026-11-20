
(herald "Index bounds regressions")

(comment "CPSA 4.5.0")

(comment "All input read from tst/regressions/index-bounds.scm")

(defprotocol index-role-length basic
  (defrole r (vars (a text)) (trace (send a)))
  (defgenrule neqRl_indx
    (forall ((x indx)) (implies (fact neq x x) (false))))
  (defgenrule neqRl_strd
    (forall ((x strd)) (implies (fact neq x x) (false))))
  (defgenrule neqRl_mesg
    (forall ((x mesg)) (implies (fact neq x x) (false)))))

(defskeleton index-role-length
  (vars (a text))
  (defstrand r 1 (a a))
  (goals
    (forall ((z strd)) (implies (p "r" z (idx 1)) (p "r" z (idx 1)))))
  (traces ((send a)))
  (label 0)
  (realized)
  (shape)
  (satisfies yes)
  (maps ((0) ((a a))))
  (origs))

(comment "Nothing left to do")

(defprotocol index-node-position basic
  (defrole r (vars (a text)) (trace (send a)))
  (defgenrule neqRl_indx
    (forall ((x indx)) (implies (fact neq x x) (false))))
  (defgenrule neqRl_strd
    (forall ((x strd)) (implies (fact neq x x) (false))))
  (defgenrule neqRl_mesg
    (forall ((x mesg)) (implies (fact neq x x) (false)))))

(defskeleton index-node-position
  (vars (a text))
  (defstrand r 1 (a a))
  (goals
    (forall ((z strd)) (implies (p "r" z 1) (state-node z (idx 0)))))
  (traces ((send a)))
  (label 1)
  (realized)
  (shape)
  (satisfies (no (state-node z (idx 0)) (z 0)))
  (maps ((0) ((a a))))
  (origs))

(comment "Nothing left to do")
