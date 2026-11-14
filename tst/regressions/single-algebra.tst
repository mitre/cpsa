
(herald "Single algebra controls")

(comment "CPSA 4.4.9")

(comment "All input read from tst/regressions/single-algebra.scm")

(defprotocol ordinary basic
  (defrole sender (vars (x text)) (trace (send x)))
  (defgenrule neqRl_indx
    (forall ((x indx)) (implies (fact neq x x) (false))))
  (defgenrule neqRl_strd
    (forall ((x strd)) (implies (fact neq x x) (false))))
  (defgenrule neqRl_mesg
    (forall ((x mesg)) (implies (fact neq x x) (false)))))

(defskeleton ordinary
  (vars (x text))
  (defstrand sender 1 (x x))
  (traces ((send x)))
  (label 0)
  (realized)
  (shape)
  (maps ((0) ((x x))))
  (origs))

(comment "Nothing left to do")

(defprotocol dh basic
  (defrole sender
    (vars (x rndx))
    (trace (send (exp (gen) x)))
    (uniq-gen x))
  (defgenrule neqRl_indx
    (forall ((x indx)) (implies (fact neq x x) (false))))
  (defgenrule neqRl_strd
    (forall ((x strd)) (implies (fact neq x x) (false))))
  (defgenrule neqRl_mesg
    (forall ((x mesg)) (implies (fact neq x x) (false)))))

(defskeleton dh
  (vars (x rndx))
  (defstrand sender 1 (x x))
  (uniq-gen x)
  (traces ((send (exp (gen) x))))
  (label 1)
  (realized)
  (shape)
  (maps ((0) ((x x))))
  (origs)
  (ugens (x (0 0))))

(comment "Nothing left to do")
