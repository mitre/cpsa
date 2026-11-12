;; Regression context: CPSA 4.4.9 ignored CPSA-added strands when checking some goals.
;; Required behavior: Check the goal over every relevant strand, including added strands.

(herald "Check goal satisfaction over newly added strands")

(defprotocol goal-new-strand-scope basic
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

;; The original producer is length two and sends "old".  The authenticated
;; consumer receives "new", so realization requires CPSA to add a distinct
;; producer strand, only to height one.  The attached goal quantifies over
;; every producer in the resulting skeleton and therefore has that added
;; height-one producer as a counterexample.
(defskeleton goal-new-strand-scope
  (vars (new old text) (ch chan))
  (defstrand consumer 1 (ch ch) (x new))
  (defstrand producer 2 (ch ch) (x old))
  (facts (neq new old))
  (goals
    (forall ((z strd))
      (implies
        (p "producer" z 1)
        (p "producer" z 2)))))
