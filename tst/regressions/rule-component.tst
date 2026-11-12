
(herald "Rule component regressions" (algebra basic))

(comment "CPSA 4.4.9")

(comment "All input read from tst/regressions/rule-component.scm")

(defprotocol component-antecedent-control basic
  (defrole r (vars (x y text)) (trace (send (cat x y))))
  (defrule mark-components
    (forall ((z strd) (x y text))
      (implies
        (and (p "r" z (idx 1)) (p "r" "y" z y) (p "r" "x" z x)
          (component x y))
        (fact component-seen x))))
  (defgenrule neqRl_indx
    (forall ((x indx)) (implies (fact neq x x) (false))))
  (defgenrule neqRl_strd
    (forall ((x strd)) (implies (fact neq x x) (false))))
  (defgenrule neqRl_mesg
    (forall ((x mesg)) (implies (fact neq x x) (false)))))

(defskeleton component-antecedent-control
  (vars (a text))
  (defstrand r 1 (x a) (y a))
  (traces ((send (cat a a))))
  (label 0)
  (realized)
  (maps ((0) ((a a))))
  (origs)
  (comment "Not closed under rules"))

(defskeleton component-antecedent-control
  (vars (a text))
  (defstrand r 1 (x a) (y a))
  (facts (component-seen a))
  (rule mark-components)
  (traces ((send (cat a a))))
  (label 1)
  (parent 0)
  (realized)
  (shape)
  (maps ((0) ((a a))))
  (origs))

(comment "Nothing left to do")

(defprotocol equality-rule-control basic
  (defrole r (vars (x y text)) (trace (send (cat x y))))
  (defrule equal-atoms
    (forall ((z strd) (x y text))
      (implies
        (and (p "r" z (idx 1)) (p "r" "y" z y) (p "r" "x" z x))
        (= x y))))
  (defgenrule neqRl_indx
    (forall ((x indx)) (implies (fact neq x x) (false))))
  (defgenrule neqRl_strd
    (forall ((x strd)) (implies (fact neq x x) (false))))
  (defgenrule neqRl_mesg
    (forall ((x mesg)) (implies (fact neq x x) (false)))))

(defskeleton equality-rule-control
  (vars (a b text))
  (defstrand r 1 (x a) (y b))
  (traces ((send (cat a b))))
  (label 2)
  (realized)
  (maps ((0) ((a a) (b b))))
  (origs)
  (comment "Not closed under rules"))

(defskeleton equality-rule-control
  (vars (b text))
  (defstrand r 1 (x b) (y b))
  (rule equal-atoms)
  (traces ((send (cat b b))))
  (label 3)
  (parent 2)
  (realized)
  (shape)
  (maps ((0) ((a b) (b b))))
  (origs))

(comment "Nothing left to do")
