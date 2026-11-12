;; Regression context: CPSA 4.4.9 accepted equality across index and message sorts.
;; Required behavior: Reject mixed-sort equality and accept the well-sorted controls.

(herald "Sorted equality controls" (algebra basic))

(defprotocol index-equality-controls basic
  (defrole r
    (vars)
    (trace (send "hello"))))

;; Positive control: an index variable may be assigned an index constant.
(defgoal index-equality-controls
  (forall ((z strd))
    (implies
      (p "r" z 1)
      (exists ((i indx))
        (= i (idx 0))))))

;; Positive control: a message variable may be assigned a message constant.
(defgoal index-equality-controls
  (forall ((z strd))
    (implies
      (p "r" z 1)
      (exists ((m mesg))
        (= m "ordinary-message")))))
