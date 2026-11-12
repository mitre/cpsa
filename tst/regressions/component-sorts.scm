;; Regression context: CPSA 4.4.9 accepted an index as an algebra component.
;; Required behavior: Reject index-valued component formulas and accept message-valued controls.

(herald "Ground component goal control" (algebra basic))

(defprotocol component-ground-control basic
  (defrole r
    (vars)
    (trace
      (send (cat "needle" "haystack")))))

;; Ground version of the same true component test.
(defgoal component-ground-control
  (forall ((z strd))
    (implies
      (p "r" z 1)
      (component "needle" (cat "needle" "haystack")))))
