;; Regression context: CPSA 4.4.9 crashed on legal existential component goals.
;; Required behavior: Satisfy the existential message and DH exponent component goals.

(herald "Existential message component goal" (algebra basic))

(defprotocol component-existential basic
  (defrole r
    (vars)
    (trace
      (send (cat "needle" "haystack")))))

;; The conclusion is true: choose m = "needle". CPSA 4.4.9 accepted this
;; well-sorted goal, but its evaluator discarded the existential-variable
;; list and crashed.
(defgoal component-existential
  (forall ((z strd))
    (implies
      (p "r" z 1)
      (exists ((m mesg))
        (component m (cat "needle" "haystack"))))))
