;; Regression context: CPSA 4.4.9 decomposed a component container before instantiating it.
;; Required behavior: Instantiate the bound container before checking its components.

(herald "Instantiate a bound component container before decomposition")

(defprotocol component-bound-container basic
  (defrole r
    (vars (m mesg) (a text))
    (trace
      (recv (cat m a)))))

(defskeleton component-bound-container
  (vars (a b text))
  (defstrand r 1 (m (cat a b)) (a a))
  (goals
    (forall ((z strd) (m mesg) (a text))
      (implies
        (and
          (p "r" z 1)
          (p "r" "m" z m)
          (p "r" "a" z a))
        (component a m))))
  (comment
    "The environment binds m to (cat a b), so a is a component of m."
    "CPSA 4.4.9 decomposed the syntax variable m before instantiating it and reported the true goal as false."))
