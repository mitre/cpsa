;; Regression context: CPSA 4.4.9 accepted invalid wrapped index constants.
;; Required behavior: Reject zero role lengths and negative node positions; accept valid controls.

(herald "Index bounds regressions")

;; positive-control

(defprotocol index-role-length basic
  (defrole r
    (vars (a text))
    (trace (send a))))

;; Positive wrapped constants are emitted by CPSA-generated rules and remain
;; valid when invalid wrapped constants are rejected.
(defgoal index-role-length
  (forall ((z strd))
    (implies (p "r" z (idx 1)) (p "r" z (idx 1)))))

;; state-control

(defprotocol index-node-position basic
  (defrole r
    (vars (a text))
    (trace (send a))))

;; This is a real node, but not a state node.  CPSA should terminate normally
;; and report that the goal is not satisfied.
(defskeleton index-node-position
  (vars (a text))
  (defstrand r 1 (a a))
  (goals
    (forall ((z strd))
      (implies (p "r" z 1) (state-node z (idx 0))))))
