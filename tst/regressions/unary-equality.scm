;; Regression context: CPSA 4.4.9 could crash when only the right equality operand was bound.
;; Required behavior: Reject impossible equalities and retain the satisfiable control shape.

(herald "Unary equality regressions" (algebra basic) (limit 20))

;; impossible

(defprotocol unary-equality-impossible basic
  (defrole r
    (vars (y mesg))
    (trace (recv y)))

  ;; The component premise is true for every x because "tag" is visibly a
  ;; component of (cat x "tag"), but CPSA's matcher can represent all those
  ;; assignments without adding x to the environment.  The first conclusion
  ;; conjunct lets the unary rewriter reach the equality before the rule is
  ;; rechecked.
  (defrule impossible-universal-equality
    (forall ((z strd) (x mesg) (y mesg))
      (implies
        (and
          (p "r" z 1)
          (p "r" "y" z y)
          (component "tag" (cat x "tag")))
        (and
          (fact gate y)
          (= (cat x "tag") y))))))

;; No value of x makes the required pair equal to the atomic tag "atom".
;; In fact the rule is universal in x, so its conclusion is impossible for
;; every completed r strand.  The analysis should finish with no shapes.
(defskeleton unary-equality-impossible
  (vars)
  (defstrand r 1 (y "atom")))

;; literal-control

(defprotocol unary-equality-literal-control basic
  (defrole r
    (vars (y mesg))
    (trace (recv y)))
  (defrule impossible-universal-equality
    (forall ((z strd) (x mesg) (y mesg))
      (implies
        (and
          (p "r" z 1)
          (p "r" "y" z y)
          (component "tag" (cat x "tag")))
        (and
          (fact gate y)
          (= (cat x "tag") "atom"))))))

(defskeleton unary-equality-literal-control
  (vars)
  (defstrand r 1 (y "atom")))

;; matched-control

(defprotocol unary-equality-matched-control basic
  (defrole r
    (vars (left right mesg))
    (trace (recv (cat left right))))
  (defrule impossible-bound-equality
    (forall ((z strd) (left right mesg))
      (implies
        (and
          (p "r" z 1)
          (p "r" "left" z left)
          (p "r" "right" z right))
        (and
          (fact gate left)
          (= left right))))))

(defskeleton unary-equality-matched-control
  (vars)
  (defstrand r 1 (left "one") (right "two")))

;; satisfiable-control

(defprotocol unary-equality-already-satisfies basic
  (defrole r
    (vars (m mesg))
    (trace
      (recv m)))
  (defrule must-be-tagged-pair
    (forall ((z strd) (m mesg))
      (implies
        (and
          (p "r" z 1)
          (p "r" "m" z m))
        (exists ((x mesg))
          (= (cat x "tag") m))))))

(defskeleton unary-equality-already-satisfies
  (vars (a text))
  (defstrand r 1 (m (cat a "tag"))))
