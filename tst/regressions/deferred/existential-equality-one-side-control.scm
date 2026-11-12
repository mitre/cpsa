;; Regression context: CPSA 4.4.9 crashed on equality with two unbound existential operands.
;; Required behavior: Satisfy the existential equality by assigning equal values.

(herald "One unbound side equality control" (algebra basic))

(defprotocol one-side-equality-control basic
  (defrole r
    (vars)
    (trace
      (send "hello"))))

;; CPSA 4.4.9 already handled this one-existential-side control correctly.
(defgoal one-side-equality-control
  (forall ((z strd))
    (implies
      (p "r" z 1)
      (exists ((x mesg))
        (= x "witness")))))
