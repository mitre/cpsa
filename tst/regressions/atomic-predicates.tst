
(herald "atom-sorted predicates receive atoms")

(comment "CPSA 4.4.9")

(comment "All input read from tst/regressions/atomic-predicates.scm")

(defprotocol atomic-predicate-control basic
  (defrole r (vars (a name) (n text)) (trace (send (enc n (pubk a)))))
  (defgenrule neqRl_indx
    (forall ((x indx)) (implies (fact neq x x) (false))))
  (defgenrule neqRl_strd
    (forall ((x strd)) (implies (fact neq x x) (false))))
  (defgenrule neqRl_mesg
    (forall ((x mesg)) (implies (fact neq x x) (false)))))

(defskeleton atomic-predicate-control
  (vars (n text) (a name))
  (defstrand r 1 (n n) (a a))
  (non-orig (privk a))
  (uniq-orig n)
  (goals
    (forall ((z strd) (a name) (n text))
      (implies
        (and (p "r" z 1) (p "r" "a" z a) (p "r" "n" z n) (non (privk a))
          (uniq n)) (and (non (privk a)) (uniq-at n z 0)))))
  (traces ((send (enc n (pubk a)))))
  (label 0)
  (realized)
  (shape)
  (satisfies yes)
  (maps ((0) ((a a) (n n))))
  (origs (n (0 0))))

(comment "Nothing left to do")
