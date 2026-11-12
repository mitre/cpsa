;; Regression context: CPSA 4.4.9 crashed on equality with two unbound existential operands.
;; Required behavior: Satisfy the existential equality by assigning equal values.

(herald "Both sides of existential equality" (algebra basic))

(defprotocol both-existential-equality basic
  (defrole r
    (vars)
    (trace
      (send "hello"))))

;; This conclusion is true in every nonempty message carrier: choose the
;; same value for x and y.  Both variables are explicitly existential.
(defgoal both-existential-equality
  (forall ((z strd))
    (implies
      (p "r" z 1)
      (exists ((x y mesg))
        (= x y)))))
