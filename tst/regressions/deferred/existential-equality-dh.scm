;; Regression context: CPSA 4.4.9 crashed on equality with two unbound existential operands.
;; Required behavior: Satisfy the existential equality by assigning equal values.

(herald "Both sides of existential DH equality" (algebra diffie-hellman))

(defprotocol both-existential-dh diffie-hellman
  (defrole r
    (vars)
    (trace
      (send (gen)))))

;; This is also logically true: choose the same exponent for x and y.
(defgoal both-existential-dh
  (forall ((z strd))
    (implies
      (p "r" z 1)
      (exists ((x y expt))
        (= x y)))))
