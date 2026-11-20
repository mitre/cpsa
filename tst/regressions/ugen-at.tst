
(herald "Distinguish origination from generation in unary ugen-at")

(comment "CPSA 4.5.0")

(comment "All input read from tst/regressions/ugen-at.scm")

(defprotocol ugen-at-orig-confusion basic
  (defrole r (vars (x text)) (trace (send (enc "payload" x)) (send x)))
  (defrule impossible-ugen-at
    (forall ((z strd) (x text))
      (implies
        (and (p "r" z (idx 2)) (p "r" "x" z x) (uniq-at x z (idx 1)))
        (ugen-at x z (idx 1)))))
  (defgenrule neqRl_indx
    (forall ((x indx)) (implies (fact neq x x) (false))))
  (defgenrule neqRl_strd
    (forall ((x strd)) (implies (fact neq x x) (false))))
  (defgenrule neqRl_mesg
    (forall ((x mesg)) (implies (fact neq x x) (false)))))

(defskeleton ugen-at-orig-confusion
  (vars (x text))
  (defstrand r 2 (x x))
  (uniq-orig x)
  (comment
    "Expected: no shape, because impossible-ugen-at demands generation at node 1 while x is generated at node 0."
    "CPSA 4.4.9 repeatedly rewrote the unchanged skeleton and timed out before emitting a terminal skeleton.")
  (traces ((send (enc "payload" x)) (send x)))
  (label 0)
  (realized)
  (maps ((0) ((x x))))
  (origs (x (0 1)))
  (comment "Not closed under rules"))

(comment "Nothing left to do")
