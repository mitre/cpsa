
(herald "Channel isomorphism regressions" (bound 8) (limit 2000))

(comment "CPSA 4.5.0")

(comment "All input read from tst/regressions/channel-isomorphism.scm")

(comment "Strand count bounded at 8")

(defprotocol channel-gist basic
  (defrole r (vars (c chan) (x text)) (trace (send c x)))
  (defrule auth-or-conf
    (forall ((z strd) (c chan))
      (implies
        (and (p "r" z (idx 1)) (p "r" "c" z c))
        (or (auth c) (conf c)))))
  (defgenrule neqRl_indx
    (forall ((x indx)) (implies (fact neq x x) (false))))
  (defgenrule neqRl_strd
    (forall ((x strd)) (implies (fact neq x x) (false))))
  (defgenrule neqRl_mesg
    (forall ((x mesg)) (implies (fact neq x x) (false)))))

(defskeleton channel-gist
  (vars (x text) (c chan))
  (defstrand r 1 (x x) (c c))
  (traces ((send c x)))
  (label 0)
  (realized)
  (maps ((0) ((c c) (x x))))
  (origs)
  (comment "Not closed under rules"))

(defskeleton channel-gist
  (vars (x text) (c chan))
  (defstrand r 1 (x x) (c c))
  (auth c)
  (rule auth-or-conf)
  (traces ((send c x)))
  (label 1)
  (parent 0)
  (realized)
  (shape)
  (maps ((0) ((c c) (x x))))
  (origs))

(defskeleton channel-gist
  (vars (x text) (c chan))
  (defstrand r 1 (x x) (c c))
  (conf c)
  (rule auth-or-conf)
  (traces ((send c x)))
  (label 2)
  (parent 0)
  (realized)
  (shape)
  (maps ((0) ((c c) (x x))))
  (origs))

(comment "Nothing left to do")

(defprotocol channel-gist-soundness basic
  (defrole r (vars (c chan) (x text)) (trace (send c x)))
  (defrule auth-implies-conf
    (forall ((z strd) (c chan))
      (implies
        (and (p "r" z (idx 1)) (p "r" "c" z c) (auth c))
        (conf c))))
  (defgenrule neqRl_indx
    (forall ((x indx)) (implies (fact neq x x) (false))))
  (defgenrule neqRl_strd
    (forall ((x strd)) (implies (fact neq x x) (false))))
  (defgenrule neqRl_mesg
    (forall ((x mesg)) (implies (fact neq x x) (false)))))

(defskeleton channel-gist-soundness
  (vars (x text) (c chan))
  (defstrand r 1 (x x) (c c))
  (auth c)
  (traces ((send c x)))
  (label 3)
  (realized)
  (maps ((0) ((c c) (x x))))
  (origs)
  (comment "Not closed under rules"))

(defskeleton channel-gist-soundness
  (vars (x text) (c chan))
  (defstrand r 1 (x x) (c c))
  (conf c)
  (auth c)
  (rule auth-implies-conf)
  (traces ((send c x)))
  (label 4)
  (parent 3)
  (realized)
  (shape)
  (maps ((0) ((c c) (x x))))
  (origs))

(comment "Nothing left to do")

(defprotocol channel-iso-soundness basic
  (defrole r (vars (c chan) (x text)) (trace (send c x)))
  (defrule auth-or-marker
    (forall ((c chan) (z strd))
      (implies
        (and (p "r" z (idx 1)) (p "r" "c" z c))
        (or (auth c) (fact marker c)))))
  (defgenrule neqRl_indx
    (forall ((x indx)) (implies (fact neq x x) (false))))
  (defgenrule neqRl_strd
    (forall ((x strd)) (implies (fact neq x x) (false))))
  (defgenrule neqRl_mesg
    (forall ((x mesg)) (implies (fact neq x x) (false)))))

(defskeleton channel-iso-soundness
  (vars (x text) (c chan))
  (defstrand r 1 (x x) (c c))
  (goals
    (forall ((c chan) (z strd))
      (implies (and (p "r" z 1) (p "r" "c" z c)) (fact marker c))))
  (comment
    "Expected failure: auth-or-marker has an authenticated-only branch.")
  (traces ((send c x)))
  (label 5)
  (realized)
  (maps ((0) ((c c) (x x))))
  (origs)
  (comment "Not closed under rules"))

(defskeleton channel-iso-soundness
  (vars (x text) (c chan))
  (defstrand r 1 (x x) (c c))
  (auth c)
  (goals
    (forall ((c chan) (z strd))
      (implies (and (p "r" z 1) (p "r" "c" z c)) (fact marker c))))
  (comment
    "Expected failure: auth-or-marker has an authenticated-only branch.")
  (rule auth-or-marker)
  (traces ((send c x)))
  (label 6)
  (parent 5)
  (realized)
  (shape)
  (satisfies (no (fact marker c) (c c) (z 0)))
  (maps ((0) ((c c) (x x))))
  (origs))

(defskeleton channel-iso-soundness
  (vars (x text) (c chan))
  (defstrand r 1 (x x) (c c))
  (facts (marker c))
  (goals
    (forall ((c chan) (z strd))
      (implies (and (p "r" z 1) (p "r" "c" z c)) (fact marker c))))
  (comment
    "Expected failure: auth-or-marker has an authenticated-only branch.")
  (rule auth-or-marker)
  (traces ((send c x)))
  (label 7)
  (parent 5)
  (realized)
  (shape)
  (satisfies yes)
  (maps ((0) ((c c) (x x))))
  (origs))

(comment "Nothing left to do")

(defprotocol channel-iso-soundness basic
  (defrole r (vars (c chan) (x text)) (trace (send c x)))
  (defrule auth-or-marker
    (forall ((c chan) (z strd))
      (implies
        (and (p "r" z (idx 1)) (p "r" "c" z c))
        (or (auth c) (fact marker c)))))
  (defgenrule neqRl_indx
    (forall ((x indx)) (implies (fact neq x x) (false))))
  (defgenrule neqRl_strd
    (forall ((x strd)) (implies (fact neq x x) (false))))
  (defgenrule neqRl_mesg
    (forall ((x mesg)) (implies (fact neq x x) (false)))))

(defskeleton channel-iso-soundness
  (vars (x text) (c chan))
  (defstrand r 1 (x x) (c c))
  (auth c)
  (goals
    (forall ((c chan) (z strd))
      (implies (and (p "r" z 1) (p "r" "c" z c)) (fact marker c))))
  (comment
    "Counterexample omitted by CPSA 4.4.9; expected satisfies no.")
  (traces ((send c x)))
  (label 8)
  (realized)
  (shape)
  (satisfies (no (fact marker c) (c c) (z 0)))
  (maps ((0) ((c c) (x x))))
  (origs))

(comment "Nothing left to do")
