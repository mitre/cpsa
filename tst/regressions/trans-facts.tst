
(herald "Trans facts regressions")

(comment "CPSA 4.4.9")

(comment "All input read from tst/regressions/trans-facts.scm")

(defprotocol trans-fact-collision basic
  (defrole writer (vars (l locn)) (trace (stor l "value")))
  (defgenrule neqRl_indx
    (forall ((x indx)) (implies (fact neq x x) (false))))
  (defgenrule neqRl_strd
    (forall ((x strd)) (implies (fact neq x x) (false))))
  (defgenrule neqRl_mesg
    (forall ((x mesg)) (implies (fact neq x x) (false)))))

(defskeleton trans-fact-collision
  (vars (pt pval) (l locn))
  (defstrand writer 1 (l l))
  (goals
    (forall ((z strd))
      (implies (p "writer" z 1) (fact trans z (idx 0)))))
  (traces ((stor l (cat pt "value"))))
  (label 0)
  (realized)
  (shape)
  (satisfies (no (fact trans z (idx 0)) (z 0)))
  (maps ((0) ((l l))))
  (origs (pt (0 0))))

(comment "Nothing left to do")

(defprotocol trans-fact-control basic
  (defrole writer (vars (l locn)) (trace (stor l "value")))
  (defgenrule neqRl_indx
    (forall ((x indx)) (implies (fact neq x x) (false))))
  (defgenrule neqRl_strd
    (forall ((x strd)) (implies (fact neq x x) (false))))
  (defgenrule neqRl_mesg
    (forall ((x mesg)) (implies (fact neq x x) (false)))))

(defskeleton trans-fact-control
  (vars (pt pval) (l locn))
  (defstrand writer 1 (l l))
  (goals
    (forall ((z strd))
      (implies (p "writer" z 1) (fact application-trans z (idx 0)))))
  (traces ((stor l (cat pt "value"))))
  (label 1)
  (realized)
  (shape)
  (satisfies (no (fact application-trans z (idx 0)) (z 0)))
  (maps ((0) ((l l))))
  (origs (pt (0 0))))

(comment "Nothing left to do")

(defprotocol trans-fact-hidden basic
  (defrole sender (vars (x text)) (trace (send x)))
  (defgenrule neqRl_indx
    (forall ((x indx)) (implies (fact neq x x) (false))))
  (defgenrule neqRl_strd
    (forall ((x strd)) (implies (fact neq x x) (false))))
  (defgenrule neqRl_mesg
    (forall ((x mesg)) (implies (fact neq x x) (false)))))

(defskeleton trans-fact-hidden
  (vars (x text))
  (defstrand sender 1 (x x))
  (facts (trans x "application-tag"))
  (traces ((send x)))
  (label 2)
  (realized)
  (shape)
  (maps ((0) ((x x))))
  (origs))

(comment "Nothing left to do")
