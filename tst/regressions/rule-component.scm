;; Regression context: CPSA 4.4.9 accepted unsupported component conclusions and then crashed.
;; Required behavior: Reject component rule conclusions; keep antecedent and equality controls valid.

(herald "Rule component regressions" (algebra basic))

;; antecedent-control

(defprotocol component-antecedent-control basic
  (defrole r
    (vars (x y text))
    (trace
      (send (cat x y))))

  ;; Component is implemented in antecedents.  With x and y equal, this rule
  ;; should add the marker fact.
  (defrule mark-components
    (forall ((z strd) (x y text))
      (implies
        (and
          (p "r" z 1)
          (p "r" "x" z x)
          (p "r" "y" z y)
          (component x y))
        (fact component-seen x)))))

(defskeleton component-antecedent-control
  (vars (a text))
  (defstrand r 1 (x a) (y a)))

;; equality-control

(defprotocol equality-rule-control basic
  (defrole r
    (vars (x y text))
    (trace
      (send (cat x y))))

  ;; For an atomic container y, (component x y) is equivalent to x = y.
  ;; CPSA can impose that equality without crashing.
  (defrule equal-atoms
    (forall ((z strd) (x y text))
      (implies
        (and
          (p "r" z 1)
          (p "r" "x" z x)
          (p "r" "y" z y))
        (= x y)))))

(defskeleton equality-rule-control
  (vars (a b text))
  (defstrand r 1 (x a) (y b)))
