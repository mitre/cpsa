;; Regression context: CPSA 4.4.9 ignored CPSA-added strands when checking some goals.
;; Required behavior: Check the goal over every relevant strand, including added strands.

(herald "Control: the same counterexample strand starts in the POV")

(defprotocol goal-new-strand-scope-control basic
  (defrole producer
    (vars (ch chan) (x text))
    (trace
      (send ch x)
      (recv "finish"))
    (auth ch))
  (defrole consumer
    (vars (ch chan) (x text))
    (trace
      (recv ch x))
    (auth ch)))

;; This point of view already contains the same height-one producer that
;; CPSA adds in goal-scope-added-strand.scm. The final skeleton has the same relevant
;; structure. CPSA 4.4.9 correctly checked this initial producer and reported
;; the goal counterexample, unlike the dynamically added producer.
(defskeleton goal-new-strand-scope-control
  (vars (new old text) (ch chan))
  (defstrand consumer 1 (ch ch) (x new))
  (defstrand producer 2 (ch ch) (x old))
  (defstrand producer 1 (ch ch) (x new))
  (precedes ((2 0) (0 0)))
  (facts (neq new old))
  (goals
    (forall ((z strd))
      (implies
        (p "producer" z 1)
        (p "producer" z 2)))))
