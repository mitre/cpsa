;; Regression context: CPSA 4.4.9 lost successors with distinct channel assumptions.
;; Required behavior: Preserve channel-distinct shapes, required assumptions, and goal counterexamples.

(herald "Channel isomorphism regressions" (bound 8) (limit 2000))

;; alternatives

(defprotocol channel-gist basic
  (defrole r
    (vars (c chan) (x text))
    (trace (send c x)))

  ;; The axiom permits two genuinely different cases.  They are not
  ;; homomorphic: one assumes c authenticated, the other confidential.
  (defrule auth-or-conf
    (forall ((z strd) (c chan))
      (implies
        (and (p "r" z 1) (p "r" "c" z c))
        (or (auth c) (conf c))))))

(defskeleton channel-gist
  (vars (c chan) (x text))
  (defstrand r 1 (c c) (x x)))

;; closure-control

(defprotocol channel-gist-soundness basic
  (defrole r
    (vars (c chan) (x text))
    (trace (send c x)))

  ;; Every authenticated c used by an r strand is required by this axiom to
  ;; be confidential as well.
  (defrule auth-implies-conf
    (forall ((z strd) (c chan))
      (implies
        (and (p "r" z 1) (p "r" "c" z c) (auth c))
        (conf c)))))

(defskeleton channel-gist-soundness
  (vars (c chan) (x text))
  (defstrand r 1 (c c) (x x))
  (auth c))

;; goal-counterexample

(defprotocol channel-iso-soundness basic
  (defrole r
    (vars (c chan) (x text))
    (trace
      (send c x)))

  ;; The theory permits either an authenticated channel or a marker fact.
  ;; The authenticated-only branch is therefore a counterexample to the
  ;; marker goal below.
  (defrule auth-or-marker
    (forall ((c chan) (z strd))
      (implies
        (and (p "r" z 1)
             (p "r" "c" z c))
        (or (auth c)
            (fact marker c))))))

(defgoal channel-iso-soundness
  (forall ((c chan) (z strd))
    (implies
      (and (p "r" z 1)
           (p "r" "c" z c))
      (fact marker c)))
  (comment
    "Expected failure: auth-or-marker has an authenticated-only branch."))

;; Control: supply the branch CPSA 4.4.9 omitted and ask the identical goal.
;; CPSA 4.4.9 accepted this explicit witness and correctly reported no.
(defskeleton channel-iso-soundness
  (vars (c chan) (x text))
  (defstrand r 1 (c c) (x x))
  (auth c)
  (goals
    (forall ((c chan) (z strd))
      (implies
        (and (p "r" z 1)
             (p "r" "c" z c))
        (fact marker c))))
  (comment "Counterexample omitted by CPSA 4.4.9; expected satisfies no."))
