
(herald "State locations collapse during receive solving")

(comment "CPSA 4.5.0")

(comment "All input read from tst/regressions/state-locations.scm")

(defprotocol location-collapse-search basic
  (defrole double-store
    (vars (l0 l1 locn) (k skey))
    (trace (stor l0 "first") (stor l1 "second")
      (recv (enc "collapse" l0 l1 k))))
  (defrole double-load
    (vars (l0 l1 locn) (k skey))
    (trace (load l0 "first") (load l1 "second")
      (recv (enc "collapse" l0 l1 k))))
  (defrole same-location-sender
    (vars (l locn) (k skey))
    (trace (send (enc "collapse" l l k))))
  (defgenrule neqRl_indx
    (forall ((x indx)) (implies (fact neq x x) (false))))
  (defgenrule neqRl_strd
    (forall ((x strd)) (implies (fact neq x x) (false))))
  (defgenrule neqRl_mesg
    (forall ((x mesg)) (implies (fact neq x x) (false))))
  (defgenrule scissorsRule
    (forall ((z0 z1 z2 strd) (i0 i1 i2 indx))
      (implies
        (and (trans z0 i0) (trans z1 i1) (trans z2 i2)
          (leads-to z0 i0 z1 i1) (leads-to z0 i0 z2 i2))
        (and (= z1 z2) (= i1 i2)))))
  (defgenrule cakeRule
    (forall ((z0 z1 z2 strd) (i0 i1 i2 indx))
      (implies
        (and (trans z0 i0) (trans z1 i1) (leads-to z0 i0 z1 i1)
          (leads-to z0 i0 z2 i2) (prec z1 i1 z2 i2)) (false))))
  (defgenrule no-interruption
    (forall ((z0 z1 z2 strd) (i0 i1 i2 indx))
      (implies
        (and (leads-to z0 i0 z2 i2) (trans z1 i1)
          (same-locn z0 i0 z1 i1) (prec z0 i0 z1 i1) (prec z1 i1 z2 i2))
        (false))))
  (defgenrule discreteAfter
    (forall ((z0 z1 z2 strd) (i0 i1 i2 indx))
      (implies
        (and (trans z0 i0) (trans z2 i2) (leads-to z0 i0 z1 i1)
          (same-locn z0 i0 z2 i2) (prec z0 i0 z2 i2))
        (or (and (= z1 z2) (= i1 i2)) (prec z1 i1 z2 i2)))))
  (defgenrule discreteBefore
    (forall ((z0 z1 z2 strd) (i0 i1 i2 indx))
      (implies
        (and (trans z0 i0) (trans z1 i1) (same-locn z0 i0 z1 i1)
          (leads-to z1 i1 z2 i2) (prec z0 i0 z2 i2))
        (or (and (= z0 z1) (= i0 i1)) (prec z0 i0 z1 i1)))))
  (defgenrule eff-double-store-0
    (forall ((i indx) (z1 z strd))
      (implies (and (p "double-store" z (idx 1)) (prec z (idx 0) z1 i))
        (or (= z z1)
          (and (p "double-store" z (idx 2)) (prec z (idx 1) z1 i))))))
  (defgenrule cau-double-load-1
    (forall ((i indx) (z1 z strd))
      (implies (and (p "double-load" z (idx 2)) (prec z1 i z (idx 1)))
        (or (= z z1) (prec z1 i z (idx 0))))))
  (defgenrule eff-double-load-2
    (forall ((i indx) (z1 z strd))
      (implies (and (p "double-load" z (idx 3)) (prec z (idx 2) z1 i))
        (or (= z z1)
          (and (p "double-load" z (idx 2)) (prec z (idx 1) z1 i)))))))

(defskeleton location-collapse-search
  (vars (k skey) (pt pt-0 pval) (l0 l1 locn))
  (defstrand double-store 3 (k k) (l0 l0) (l1 l1))
  (non-orig k)
  (traces
    ((stor l0 (cat pt "first")) (stor l1 (cat pt-0 "second"))
      (recv (enc "collapse" l0 l1 k))))
  (label 0)
  (unrealized (0 2))
  (dead)
  (maps ((0) ((l0 l0) (l1 l1) (k k))))
  (origs (pt-0 (0 1)) (pt (0 0)))
  (comment "empty cohort"))

(comment "Nothing left to do")

(defprotocol location-collapse-search basic
  (defrole double-store
    (vars (l0 l1 locn) (k skey))
    (trace (stor l0 "first") (stor l1 "second")
      (recv (enc "collapse" l0 l1 k))))
  (defrole double-load
    (vars (l0 l1 locn) (k skey))
    (trace (load l0 "first") (load l1 "second")
      (recv (enc "collapse" l0 l1 k))))
  (defrole same-location-sender
    (vars (l locn) (k skey))
    (trace (send (enc "collapse" l l k))))
  (defgenrule neqRl_indx
    (forall ((x indx)) (implies (fact neq x x) (false))))
  (defgenrule neqRl_strd
    (forall ((x strd)) (implies (fact neq x x) (false))))
  (defgenrule neqRl_mesg
    (forall ((x mesg)) (implies (fact neq x x) (false))))
  (defgenrule scissorsRule
    (forall ((z0 z1 z2 strd) (i0 i1 i2 indx))
      (implies
        (and (trans z0 i0) (trans z1 i1) (trans z2 i2)
          (leads-to z0 i0 z1 i1) (leads-to z0 i0 z2 i2))
        (and (= z1 z2) (= i1 i2)))))
  (defgenrule cakeRule
    (forall ((z0 z1 z2 strd) (i0 i1 i2 indx))
      (implies
        (and (trans z0 i0) (trans z1 i1) (leads-to z0 i0 z1 i1)
          (leads-to z0 i0 z2 i2) (prec z1 i1 z2 i2)) (false))))
  (defgenrule no-interruption
    (forall ((z0 z1 z2 strd) (i0 i1 i2 indx))
      (implies
        (and (leads-to z0 i0 z2 i2) (trans z1 i1)
          (same-locn z0 i0 z1 i1) (prec z0 i0 z1 i1) (prec z1 i1 z2 i2))
        (false))))
  (defgenrule discreteAfter
    (forall ((z0 z1 z2 strd) (i0 i1 i2 indx))
      (implies
        (and (trans z0 i0) (trans z2 i2) (leads-to z0 i0 z1 i1)
          (same-locn z0 i0 z2 i2) (prec z0 i0 z2 i2))
        (or (and (= z1 z2) (= i1 i2)) (prec z1 i1 z2 i2)))))
  (defgenrule discreteBefore
    (forall ((z0 z1 z2 strd) (i0 i1 i2 indx))
      (implies
        (and (trans z0 i0) (trans z1 i1) (same-locn z0 i0 z1 i1)
          (leads-to z1 i1 z2 i2) (prec z0 i0 z2 i2))
        (or (and (= z0 z1) (= i0 i1)) (prec z0 i0 z1 i1)))))
  (defgenrule eff-double-store-0
    (forall ((i indx) (z1 z strd))
      (implies (and (p "double-store" z (idx 1)) (prec z (idx 0) z1 i))
        (or (= z z1)
          (and (p "double-store" z (idx 2)) (prec z (idx 1) z1 i))))))
  (defgenrule cau-double-load-1
    (forall ((i indx) (z1 z strd))
      (implies (and (p "double-load" z (idx 2)) (prec z1 i z (idx 1)))
        (or (= z z1) (prec z1 i z (idx 0))))))
  (defgenrule eff-double-load-2
    (forall ((i indx) (z1 z strd))
      (implies (and (p "double-load" z (idx 3)) (prec z (idx 2) z1 i))
        (or (= z z1)
          (and (p "double-load" z (idx 2)) (prec z (idx 1) z1 i)))))))

(defskeleton location-collapse-search
  (vars (k skey) (pt pt-0 pval) (l0 l1 locn))
  (defstrand double-load 3 (k k) (l0 l0) (l1 l1))
  (non-orig k)
  (traces
    ((load l0 (cat pt "first")) (load l1 (cat pt-0 "second"))
      (recv (enc "collapse" l0 l1 k))))
  (label 1)
  (unrealized (0 2))
  (dead)
  (maps ((0) ((l0 l0) (l1 l1) (k k))))
  (origs)
  (comment "empty cohort"))

(comment "Nothing left to do")
