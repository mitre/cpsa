;; Regression context: CPSA 4.4.9 crashed on legal existential component goals.
;; Required behavior: Satisfy the existential message and DH exponent component goals.

(herald "Existential DH exponent component goal"
  (algebra diffie-hellman))

(defprotocol component-existential-dh diffie-hellman
  (defrole r
    (vars)
    (trace (send "hello"))))

;; This is true: (one), of sort expt, is a component of the tuple.
(defgoal component-existential-dh
  (forall ((z strd))
    (implies
      (p "r" z 1)
      (exists ((e expt))
        (component e (cat (one) "right"))))))
