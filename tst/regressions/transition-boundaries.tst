
(herald "Transition boundaries regressions")

(comment "CPSA 4.4.9")

(comment
  "All input read from tst/regressions/transition-boundaries.scm")

(defprotocol transition-channel-send-alias basic
  (defrole mixed
    (vars (endpoint name))
    (trace (load endpoint "old") (send endpoint "network-message")))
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
  (defgenrule eff-mixed-1
    (forall ((i indx) (z1 z strd))
      (implies (and (p "mixed" z (idx 2)) (prec z (idx 1) z1 i))
        (or (= z z1)
          (and (p "mixed" z (idx 1)) (prec z (idx 0) z1 i)))))))

(defskeleton transition-channel-send-alias
  (vars (endpoint name) (pt pval))
  (defstrand mixed 2 (endpoint endpoint))
  (goals
    (forall ((z strd)) (implies (p "mixed" z 2) (trans z (idx 0)))))
  (traces
    ((load endpoint (cat pt "old")) (send endpoint "network-message")))
  (label 0)
  (realized)
  (shape)
  (satisfies (no (trans z (idx 0)) (z 0)))
  (maps ((0) ((endpoint endpoint))))
  (origs))

(comment "Nothing left to do")

(defprotocol transition-crosses-channel-boundary basic
  (defrole mixed
    (vars (l locn) (ch chan))
    (trace (load l "old") (recv ch "separator") (stor l "new")))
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
  (defgenrule eff-mixed-1
    (forall ((i indx) (z1 z strd))
      (implies (and (p "mixed" z (idx 2)) (prec z (idx 1) z1 i))
        (or (= z z1)
          (and (p "mixed" z (idx 1)) (prec z (idx 0) z1 i)))))))

(defskeleton transition-crosses-channel-boundary
  (vars (pt pt-0 pval) (ch chan) (l locn))
  (defstrand mixed 3 (ch ch) (l l))
  (goals
    (forall ((z strd)) (implies (p "mixed" z 3) (trans z (idx 0)))))
  (traces
    ((load l (cat pt "old")) (recv ch "separator")
      (stor l (cat pt-0 "new"))))
  (label 1)
  (realized)
  (shape)
  (satisfies (no (trans z (idx 0)) (z 0)))
  (maps ((0) ((l l) (ch ch))))
  (origs (pt-0 (0 2))))

(comment "Nothing left to do")

(defprotocol transition-kind-boundary-regression basic
  (defrole send-control
    (vars (location endpoint name))
    (trace (load location "old") (send endpoint "network-message")))
  (defrole plain-boundary-control
    (vars (l locn))
    (trace (load l "old") (recv "separator") (stor l "new")))
  (defrole adjacent
    (vars (l locn))
    (trace (load l "old") (stor l "new")))
  (defrole multiple
    (vars (l0 l1 locn))
    (trace (load l0 "old-0") (load l1 "old-1") (stor l1 "new-1")
      (stor l0 "new-0")))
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
  (defgenrule eff-send-control-1
    (forall ((i indx) (z1 z strd))
      (implies (and (p "send-control" z (idx 2)) (prec z (idx 1) z1 i))
        (or (= z z1)
          (and (p "send-control" z (idx 1)) (prec z (idx 0) z1 i))))))
  (defgenrule eff-plain-boundary-control-1
    (forall ((i indx) (z1 z strd))
      (implies
        (and (p "plain-boundary-control" z (idx 2))
          (prec z (idx 1) z1 i))
        (or (= z z1)
          (and (p "plain-boundary-control" z (idx 1))
            (prec z (idx 0) z1 i))))))
  (defgenrule cau-multiple-1
    (forall ((i indx) (z1 z strd))
      (implies (and (p "multiple" z (idx 2)) (prec z1 i z (idx 1)))
        (or (= z z1) (prec z1 i z (idx 0))))))
  (defgenrule eff-multiple-2
    (forall ((i indx) (z1 z strd))
      (implies (and (p "multiple" z (idx 3)) (prec z (idx 2) z1 i))
        (or (= z z1)
          (and (p "multiple" z (idx 4)) (prec z (idx 3) z1 i)))))))

(defskeleton transition-kind-boundary-regression
  (vars (location endpoint name) (pt pval))
  (defstrand send-control 2 (location location) (endpoint endpoint))
  (goals
    (forall ((z strd))
      (implies (p "send-control" z 2) (trans z (idx 0)))))
  (traces
    ((load location (cat pt "old")) (send endpoint "network-message")))
  (label 2)
  (realized)
  (shape)
  (satisfies (no (trans z (idx 0)) (z 0)))
  (maps ((0) ((location location) (endpoint endpoint))))
  (origs))

(comment "Nothing left to do")

(defprotocol transition-kind-boundary-regression basic
  (defrole send-control
    (vars (location endpoint name))
    (trace (load location "old") (send endpoint "network-message")))
  (defrole plain-boundary-control
    (vars (l locn))
    (trace (load l "old") (recv "separator") (stor l "new")))
  (defrole adjacent
    (vars (l locn))
    (trace (load l "old") (stor l "new")))
  (defrole multiple
    (vars (l0 l1 locn))
    (trace (load l0 "old-0") (load l1 "old-1") (stor l1 "new-1")
      (stor l0 "new-0")))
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
  (defgenrule eff-send-control-1
    (forall ((i indx) (z1 z strd))
      (implies (and (p "send-control" z (idx 2)) (prec z (idx 1) z1 i))
        (or (= z z1)
          (and (p "send-control" z (idx 1)) (prec z (idx 0) z1 i))))))
  (defgenrule eff-plain-boundary-control-1
    (forall ((i indx) (z1 z strd))
      (implies
        (and (p "plain-boundary-control" z (idx 2))
          (prec z (idx 1) z1 i))
        (or (= z z1)
          (and (p "plain-boundary-control" z (idx 1))
            (prec z (idx 0) z1 i))))))
  (defgenrule cau-multiple-1
    (forall ((i indx) (z1 z strd))
      (implies (and (p "multiple" z (idx 2)) (prec z1 i z (idx 1)))
        (or (= z z1) (prec z1 i z (idx 0))))))
  (defgenrule eff-multiple-2
    (forall ((i indx) (z1 z strd))
      (implies (and (p "multiple" z (idx 3)) (prec z (idx 2) z1 i))
        (or (= z z1)
          (and (p "multiple" z (idx 4)) (prec z (idx 3) z1 i)))))))

(defskeleton transition-kind-boundary-regression
  (vars (pt pt-0 pval) (l locn))
  (defstrand plain-boundary-control 3 (l l))
  (goals
    (forall ((z strd))
      (implies (p "plain-boundary-control" z 3) (trans z (idx 0)))))
  (traces
    ((load l (cat pt "old")) (recv "separator")
      (stor l (cat pt-0 "new"))))
  (label 3)
  (realized)
  (shape)
  (satisfies (no (trans z (idx 0)) (z 0)))
  (maps ((0) ((l l))))
  (origs (pt-0 (0 2))))

(comment "Nothing left to do")

(defprotocol transition-kind-boundary-regression basic
  (defrole send-control
    (vars (location endpoint name))
    (trace (load location "old") (send endpoint "network-message")))
  (defrole plain-boundary-control
    (vars (l locn))
    (trace (load l "old") (recv "separator") (stor l "new")))
  (defrole adjacent
    (vars (l locn))
    (trace (load l "old") (stor l "new")))
  (defrole multiple
    (vars (l0 l1 locn))
    (trace (load l0 "old-0") (load l1 "old-1") (stor l1 "new-1")
      (stor l0 "new-0")))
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
  (defgenrule eff-send-control-1
    (forall ((i indx) (z1 z strd))
      (implies (and (p "send-control" z (idx 2)) (prec z (idx 1) z1 i))
        (or (= z z1)
          (and (p "send-control" z (idx 1)) (prec z (idx 0) z1 i))))))
  (defgenrule eff-plain-boundary-control-1
    (forall ((i indx) (z1 z strd))
      (implies
        (and (p "plain-boundary-control" z (idx 2))
          (prec z (idx 1) z1 i))
        (or (= z z1)
          (and (p "plain-boundary-control" z (idx 1))
            (prec z (idx 0) z1 i))))))
  (defgenrule cau-multiple-1
    (forall ((i indx) (z1 z strd))
      (implies (and (p "multiple" z (idx 2)) (prec z1 i z (idx 1)))
        (or (= z z1) (prec z1 i z (idx 0))))))
  (defgenrule eff-multiple-2
    (forall ((i indx) (z1 z strd))
      (implies (and (p "multiple" z (idx 3)) (prec z (idx 2) z1 i))
        (or (= z z1)
          (and (p "multiple" z (idx 4)) (prec z (idx 3) z1 i)))))))

(defskeleton transition-kind-boundary-regression
  (vars (pt pt-0 pval) (l locn))
  (defstrand adjacent 2 (l l))
  (goals
    (forall ((z strd))
      (implies (p "adjacent" z 2)
        (and (trans z (idx 0)) (trans z (idx 1))))))
  (traces ((load l (cat pt "old")) (stor l (cat pt-0 "new"))))
  (label 4)
  (realized)
  (shape)
  (satisfies yes)
  (maps ((0) ((l l))))
  (origs (pt-0 (0 1))))

(comment "Nothing left to do")

(defprotocol transition-kind-boundary-regression basic
  (defrole send-control
    (vars (location endpoint name))
    (trace (load location "old") (send endpoint "network-message")))
  (defrole plain-boundary-control
    (vars (l locn))
    (trace (load l "old") (recv "separator") (stor l "new")))
  (defrole adjacent
    (vars (l locn))
    (trace (load l "old") (stor l "new")))
  (defrole multiple
    (vars (l0 l1 locn))
    (trace (load l0 "old-0") (load l1 "old-1") (stor l1 "new-1")
      (stor l0 "new-0")))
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
  (defgenrule eff-send-control-1
    (forall ((i indx) (z1 z strd))
      (implies (and (p "send-control" z (idx 2)) (prec z (idx 1) z1 i))
        (or (= z z1)
          (and (p "send-control" z (idx 1)) (prec z (idx 0) z1 i))))))
  (defgenrule eff-plain-boundary-control-1
    (forall ((i indx) (z1 z strd))
      (implies
        (and (p "plain-boundary-control" z (idx 2))
          (prec z (idx 1) z1 i))
        (or (= z z1)
          (and (p "plain-boundary-control" z (idx 1))
            (prec z (idx 0) z1 i))))))
  (defgenrule cau-multiple-1
    (forall ((i indx) (z1 z strd))
      (implies (and (p "multiple" z (idx 2)) (prec z1 i z (idx 1)))
        (or (= z z1) (prec z1 i z (idx 0))))))
  (defgenrule eff-multiple-2
    (forall ((i indx) (z1 z strd))
      (implies (and (p "multiple" z (idx 3)) (prec z (idx 2) z1 i))
        (or (= z z1)
          (and (p "multiple" z (idx 4)) (prec z (idx 3) z1 i)))))))

(defskeleton transition-kind-boundary-regression
  (vars (pt pt-0 pt-1 pt-2 pval) (l0 l1 locn))
  (defstrand multiple 4 (l0 l0) (l1 l1))
  (goals
    (forall ((z strd))
      (implies (p "multiple" z 4)
        (and (trans z (idx 0)) (trans z (idx 1)) (trans z (idx 2))
          (trans z (idx 3))))))
  (traces
    ((load l0 (cat pt "old-0")) (load l1 (cat pt-0 "old-1"))
      (stor l1 (cat pt-1 "new-1")) (stor l0 (cat pt-2 "new-0"))))
  (label 5)
  (realized)
  (shape)
  (satisfies yes)
  (maps ((0) ((l0 l0) (l1 l1))))
  (origs (pt-2 (0 3)) (pt-1 (0 2))))

(comment "Nothing left to do")
