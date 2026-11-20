
(herald "Fact sorts regressions")

(comment "CPSA 4.5.0")

(comment "All input read from tst/regressions/fact-sorts.scm")

(defprotocol fact-cross-sort-goal basic
  (defrole r (vars) (trace (send "hello")))
  (defgenrule neqRl_indx
    (forall ((x indx)) (implies (fact neq x x) (false))))
  (defgenrule neqRl_strd
    (forall ((x strd)) (implies (fact neq x x) (false))))
  (defgenrule neqRl_mesg
    (forall ((x mesg)) (implies (fact neq x x) (false)))))

(defskeleton fact-cross-sort-goal
  (vars)
  (defstrand r 1)
  (facts (marker 0))
  (goals
    (forall ((z strd))
      (implies (and (p "r" z 1) (fact marker z))
        (exists ((x mesg)) (fact marker x)))))
  (traces ((send "hello")))
  (label 0)
  (realized)
  (shape)
  (satisfies (no (fact marker x) (z 0)))
  (maps ((0) ()))
  (origs))

(comment "Nothing left to do")

(defprotocol fact-same-sort-controls basic
  (defrole r (vars (m text)) (trace (send m)))
  (defgenrule neqRl_indx
    (forall ((x indx)) (implies (fact neq x x) (false))))
  (defgenrule neqRl_strd
    (forall ((x strd)) (implies (fact neq x x) (false))))
  (defgenrule neqRl_mesg
    (forall ((x mesg)) (implies (fact neq x x) (false)))))

(defskeleton fact-same-sort-controls
  (vars (m text))
  (defstrand r 1 (m m))
  (facts (strand-marker 0))
  (goals
    (forall ((z strd))
      (implies (and (p "r" z 1) (fact strand-marker z))
        (exists ((w strd)) (fact strand-marker w)))))
  (traces ((send m)))
  (label 1)
  (realized)
  (shape)
  (satisfies yes)
  (maps ((0) ((m m))))
  (origs))

(comment "Nothing left to do")

(defprotocol fact-same-sort-controls basic
  (defrole r (vars (m text)) (trace (send m)))
  (defgenrule neqRl_indx
    (forall ((x indx)) (implies (fact neq x x) (false))))
  (defgenrule neqRl_strd
    (forall ((x strd)) (implies (fact neq x x) (false))))
  (defgenrule neqRl_mesg
    (forall ((x mesg)) (implies (fact neq x x) (false)))))

(defskeleton fact-same-sort-controls
  (vars (m text))
  (defstrand r 1 (m m))
  (facts (message-marker m))
  (goals
    (forall ((z strd) (m text))
      (implies (and (p "r" z 1) (p "r" "m" z m) (fact message-marker m))
        (exists ((x mesg)) (fact message-marker x)))))
  (traces ((send m)))
  (label 2)
  (realized)
  (shape)
  (satisfies yes)
  (maps ((0) ((m m))))
  (origs))

(comment "Nothing left to do")

(defprotocol fact-same-sort-controls basic
  (defrole r (vars (m text)) (trace (send m)))
  (defgenrule neqRl_indx
    (forall ((x indx)) (implies (fact neq x x) (false))))
  (defgenrule neqRl_strd
    (forall ((x strd)) (implies (fact neq x x) (false))))
  (defgenrule neqRl_mesg
    (forall ((x mesg)) (implies (fact neq x x) (false)))))

(defskeleton fact-same-sort-controls
  (vars (i indx) (m text))
  (defstrand r 1 (m m))
  (facts (index-marker i))
  (goals
    (forall ((z strd) (i indx))
      (implies (and (p "r" z 1) (fact index-marker i))
        (exists ((j indx)) (fact index-marker j)))))
  (traces ((send m)))
  (label 3)
  (realized)
  (shape)
  (satisfies yes)
  (maps ((0) ((i i) (m m))))
  (origs))

(comment "Nothing left to do")
