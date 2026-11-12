;; Regression context: CPSA 4.4.9 accepted compound terms where atom predicates require atoms.
;; Required behavior: Reject compounds in atom predicates and accept the atomic control.

(herald "atom-sorted predicates receive atoms")

(defprotocol atomic-predicate-control basic
  (defrole r
    (vars (a name) (n text))
    (trace (send (enc n (pubk a))))))

(defgoal atomic-predicate-control
  (forall ((z strd) (a name) (n text))
    (implies
      (and
        (p "r" z 1)
        (p "r" "a" z a)
        (p "r" "n" z n)
        (non (privk a))
        (uniq n))
      (and (non (privk a)) (uniq-at n z 0)))))
