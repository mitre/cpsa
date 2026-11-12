;; Regression context: CPSA 4.4.9 looped while rewriting an impossible generation-at constraint.
;; Required behavior: Terminate without shapes for the impossible generation-at constraint.

(herald "Distinguish origination from generation in unary ugen-at")

(defprotocol ugen-at-orig-confusion basic
  (defrole r
    (vars (x text))
    (trace
      ;; x occurs outbound as an encryption key at node 0, but it is
      ;; not carried there.  Thus x is generated at node 0.
      (send (enc "payload" x))
      ;; x first occurs in a carried outbound position at node 1.
      ;; Thus x originates at node 1.
      (send x)))

  ;; This conclusion is impossible for an r strand: generation of x is
  ;; at node 0, not node 1.  A correct unary rule rewrite must reject the
  ;; branch (or, at minimum, must not record this rule as satisfied).
  (defrule impossible-ugen-at
    (forall ((z strd) (x text))
      (implies
        (and
          (p "r" z 2)
          (p "r" "x" z x)
          (uniq-at x z 1))
        (ugen-at x z 1)))))

(defskeleton ugen-at-orig-confusion
  (vars (x text))
  (defstrand r 2 (x x))
  (uniq-orig x)
  (comment
    "Expected: no shape, because impossible-ugen-at demands generation at node 1 while x is generated at node 0."
    "CPSA 4.4.9 repeatedly rewrote the unchanged skeleton and timed out before emitting a terminal skeleton."))
