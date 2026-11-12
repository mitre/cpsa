
(herald "Unary equality regressions" (algebra basic) (limit 20))

(comment "CPSA 4.4.9")

(comment "All input read from tst/regressions/unary-equality.scm")

(comment "Step count limited to 20")

(defprotocol unary-equality-impossible basic
  (defrole r (vars (y mesg)) (trace (recv y)))
  (defrule impossible-universal-equality
    (forall ((z strd) (x y mesg))
      (implies
        (and (p "r" z (idx 1)) (p "r" "y" z y)
          (component "tag" (cat x "tag")))
        (and (fact gate y) (= (cat x "tag") y)))))
  (defgenrule neqRl_indx
    (forall ((x indx)) (implies (fact neq x x) (false))))
  (defgenrule neqRl_strd
    (forall ((x strd)) (implies (fact neq x x) (false))))
  (defgenrule neqRl_mesg
    (forall ((x mesg)) (implies (fact neq x x) (false)))))

(defskeleton unary-equality-impossible
  (vars)
  (defstrand r 1 (y "atom"))
  (traces ((recv "atom")))
  (label 0)
  (realized)
  (maps ((0) ()))
  (origs)
  (comment "Not closed under rules"))

(comment "Nothing left to do")

(defprotocol unary-equality-literal-control basic
  (defrole r (vars (y mesg)) (trace (recv y)))
  (defrule impossible-universal-equality
    (forall ((z strd) (x y mesg))
      (implies
        (and (p "r" z (idx 1)) (p "r" "y" z y)
          (component "tag" (cat x "tag")))
        (and (fact gate y) (= (cat x "tag") "atom")))))
  (defgenrule neqRl_indx
    (forall ((x indx)) (implies (fact neq x x) (false))))
  (defgenrule neqRl_strd
    (forall ((x strd)) (implies (fact neq x x) (false))))
  (defgenrule neqRl_mesg
    (forall ((x mesg)) (implies (fact neq x x) (false)))))

(defskeleton unary-equality-literal-control
  (vars)
  (defstrand r 1 (y "atom"))
  (traces ((recv "atom")))
  (label 1)
  (realized)
  (maps ((0) ()))
  (origs)
  (comment "Not closed under rules"))

(comment "Nothing left to do")

(defprotocol unary-equality-matched-control basic
  (defrole r (vars (left right mesg)) (trace (recv (cat left right))))
  (defrule impossible-bound-equality
    (forall ((z strd) (left right mesg))
      (implies
        (and (p "r" z (idx 1)) (p "r" "right" z right)
          (p "r" "left" z left))
        (and (fact gate left) (= left right)))))
  (defgenrule neqRl_indx
    (forall ((x indx)) (implies (fact neq x x) (false))))
  (defgenrule neqRl_strd
    (forall ((x strd)) (implies (fact neq x x) (false))))
  (defgenrule neqRl_mesg
    (forall ((x mesg)) (implies (fact neq x x) (false)))))

(defskeleton unary-equality-matched-control
  (vars)
  (defstrand r 1 (left "one") (right "two"))
  (traces ((recv (cat "one" "two"))))
  (label 2)
  (realized)
  (maps ((0) ()))
  (origs)
  (comment "Not closed under rules"))

(comment "Nothing left to do")

(defprotocol unary-equality-already-satisfies basic
  (defrole r (vars (m mesg)) (trace (recv m)))
  (defrule must-be-tagged-pair
    (forall ((z strd) (m mesg))
      (implies
        (and (p "r" z (idx 1)) (p "r" "m" z m))
        (exists ((x mesg)) (= (cat x "tag") m)))))
  (defgenrule neqRl_indx
    (forall ((x indx)) (implies (fact neq x x) (false))))
  (defgenrule neqRl_strd
    (forall ((x strd)) (implies (fact neq x x) (false))))
  (defgenrule neqRl_mesg
    (forall ((x mesg)) (implies (fact neq x x) (false)))))

(defskeleton unary-equality-already-satisfies
  (vars (a text))
  (defstrand r 1 (m (cat a "tag")))
  (traces ((recv (cat a "tag"))))
  (label 3)
  (realized)
  (shape)
  (maps ((0) ((a a))))
  (origs))

(comment "Nothing left to do")
