
(herald "Existential message component goal" (algebra basic))

(comment "CPSA 4.4.9")

(comment
  "All input read from tst/regressions/existential-component.scm")

(defprotocol component-existential basic
  (defrole r (vars) (trace (send (cat "needle" "haystack"))))
  (defgenrule neqRl_indx
    (forall ((x indx)) (implies (fact neq x x) (false))))
  (defgenrule neqRl_strd
    (forall ((x strd)) (implies (fact neq x x) (false))))
  (defgenrule neqRl_mesg
    (forall ((x mesg)) (implies (fact neq x x) (false)))))

(defskeleton component-existential
  (vars)
  (defstrand r 1)
  (goals
    (forall ((z strd))
      (implies (p "r" z 1)
        (exists ((m mesg)) (component m (cat "needle" "haystack"))))))
  (traces ((send (cat "needle" "haystack"))))
  (label 0)
  (realized)
  (shape)
  (satisfies yes)
  (maps ((0) ()))
  (origs))

(comment "Nothing left to do")
