;; Regression context: CPSA 4.4.9 confused channel events with state transitions.
;; Required behavior: Respect event kinds and state-segment boundaries when identifying transitions.

(herald "Transition boundaries regressions")

;; channel-alias

(defprotocol transition-channel-send-alias basic
  (defrole mixed
    (vars (endpoint name))
    (trace
      (load endpoint "old")
      (send endpoint "network-message"))))

;; The two events use the same message term as their endpoint, but event kind
;; still matters: node 1 is an ordinary channel send, not a store.  There is
;; no store anywhere in this role, so node 0 must be a pure observation.
(defgoal transition-channel-send-alias
  (forall ((z strd))
    (implies
      (p "mixed" z 2)
      (trans z (idx 0)))))

;; segment-boundary

(defprotocol transition-crosses-channel-boundary basic
  (defrole mixed
    (vars (l locn) (ch chan))
    (trace
      (load l "old")
      (recv ch "separator")
      (stor l "new"))))

;; The ordinary channel receive ends the state segment containing node 0.
;; The later store is in another segment, so node 0 is a pure observation,
;; not a transition.  The conclusion should therefore be false.
(defgoal transition-crosses-channel-boundary
  (forall ((z strd))
    (implies
      (p "mixed" z 3)
      (trans z (idx 0)))))

;; controls

;; Required goal verdicts, in order: no, no, yes, yes.
;; State transitions now have native semantics. CPSA 4.4.9 represented them
;; through generated rules and confused channel events with state events.
;; The channel-alias and segment-boundary sections below contain the minimized cases.

(defprotocol transition-kind-boundary-regression basic
  ;; Negative control: an ordinary send to a different endpoint is not
  ;; a store. Node 0 must not be a transition.
  (defrole send-control
    (vars (location endpoint name))
    (trace
      (load location "old")
      (send endpoint "network-message")))

  ;; Negative control: a plain receive ends the load's state segment.
  ;; Node 0 must not be a transition; the store at node 2 remains a
  ;; transition in its own right.
  (defrole plain-boundary-control
    (vars (l locn))
    (trace
      (load l "old")
      (recv "separator")
      (stor l "new")))

  ;; Positive control: adjacent matching load/store events form a
  ;; transition. Both node 0 and node 1 must be transitions.
  (defrole adjacent
    (vars (l locn))
    (trace
      (load l "old")
      (stor l "new")))

  ;; Positive control: both loads have matching stores in one segment.
  ;; Reversing the store order makes the first load's search pass both
  ;; another load and a store at a different location before matching.
  ;; All four nodes must be transitions.
  (defrole multiple
    (vars (l0 l1 locn))
    (trace
      (load l0 "old-0")
      (load l1 "old-1")
      (stor l1 "new-1")
      (stor l0 "new-0"))))

;; Expected: a counterexample, (satisfies (no ...)).
(defgoal transition-kind-boundary-regression
  (forall ((z strd))
    (implies
      (p "send-control" z 2)
      (trans z (idx 0)))))

;; Expected: a counterexample, (satisfies (no ...)).
(defgoal transition-kind-boundary-regression
  (forall ((z strd))
    (implies
      (p "plain-boundary-control" z 3)
      (trans z (idx 0)))))

;; Expected: (satisfies yes); check both the load and the store.
(defgoal transition-kind-boundary-regression
  (forall ((z strd))
    (implies
      (p "adjacent" z 2)
      (and
        (trans z (idx 0))
        (trans z (idx 1))))))

;; Expected: (satisfies yes); check both loads and both stores.
(defgoal transition-kind-boundary-regression
  (forall ((z strd))
    (implies
      (p "multiple" z 4)
      (and
        (trans z (idx 0))
        (trans z (idx 1))
        (trans z (idx 2))
        (trans z (idx 3))))))
