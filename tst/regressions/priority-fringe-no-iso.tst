
(herald "Priority fringe regressions")

(comment "CPSA 4.4.9")

(comment "All input read from tst/regressions/priority-fringe.scm")

(comment "Isomorphism checking disabled")

(defprotocol priority-shape basic
  (defrole receiver
    (vars (secret text) (key skey))
    (trace (recv (enc secret key)))
    (non-orig key)
    (priority (0 0)))
  (defgenrule neqRl_indx
    (forall ((x indx)) (implies (fact neq x x) (false))))
  (defgenrule neqRl_strd
    (forall ((x strd)) (implies (fact neq x x) (false))))
  (defgenrule neqRl_mesg
    (forall ((x mesg)) (implies (fact neq x x) (false)))))

(defskeleton priority-shape
  (vars (key skey) (secret text))
  (defstrand receiver 1 (key key) (secret secret))
  (non-orig key)
  (traces ((recv (enc secret key))))
  (label 0)
  (unrealized (0 0))
  (fringe)
  (maps ((0) ((secret secret) (key key))))
  (origs)
  (comment "0 in cohort"))

(comment "Nothing left to do")

(defprotocol priority-shape-control basic
  (defrole receiver
    (vars (secret text) (key skey))
    (trace (recv (enc secret key)))
    (non-orig key))
  (defgenrule neqRl_indx
    (forall ((x indx)) (implies (fact neq x x) (false))))
  (defgenrule neqRl_strd
    (forall ((x strd)) (implies (fact neq x x) (false))))
  (defgenrule neqRl_mesg
    (forall ((x mesg)) (implies (fact neq x x) (false)))))

(defskeleton priority-shape-control
  (vars (key skey) (secret text))
  (defstrand receiver 1 (key key) (secret secret))
  (non-orig key)
  (traces ((recv (enc secret key))))
  (label 1)
  (unrealized (0 0))
  (maps ((0) ((secret secret) (key key))))
  (origs)
  (comment "0 in cohort"))

(comment "Nothing left to do")
