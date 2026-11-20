
(herald "Instantiate a bound component container before decomposition")

(comment "CPSA 4.5.0")

(comment "All input read from tst/regressions/bound-component.scm")

(defprotocol component-bound-container basic
  (defrole r (vars (m mesg) (a text)) (trace (recv (cat m a))))
  (defgenrule neqRl_indx
    (forall ((x indx)) (implies (fact neq x x) (false))))
  (defgenrule neqRl_strd
    (forall ((x strd)) (implies (fact neq x x) (false))))
  (defgenrule neqRl_mesg
    (forall ((x mesg)) (implies (fact neq x x) (false)))))

(defskeleton component-bound-container
  (vars (a b text))
  (defstrand r 1 (m (cat a b)) (a a))
  (goals
    (forall ((z strd) (m mesg) (a text))
      (implies (and (p "r" z 1) (p "r" "m" z m) (p "r" "a" z a))
        (component a m))))
  (comment
    "The environment binds m to (cat a b), so a is a component of m."
    "CPSA 4.4.9 decomposed the syntax variable m before instantiating it and reported the true goal as false.")
  (traces ((recv (cat (cat a b) a))))
  (label 0)
  (realized)
  (shape)
  (satisfies yes)
  (maps ((0) ((a a) (b b))))
  (origs))

(comment "Nothing left to do")
