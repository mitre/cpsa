
(herald rule-strand-map)

(comment "CPSA 4.5.0")

(comment "All input read from tst/regressions/rule-strand-map.scm")

(defprotocol rule-strand-map basic
  (defrole device
    (vars (k skey))
    (trace (recv (enc "request" k)) (send (enc "reply" k))))
  (defrole owner
    (vars (k skey))
    (trace (send (enc "request" k)) (recv (enc "reply" k))))
  (defrole marker (vars (n text)) (trace (send n)))
  (defrule one-device-per-key
    (forall ((z z0 strd) (k skey))
      (implies
        (and (p "device" z0 (idx 1)) (p "device" z (idx 1))
          (p "device" "k" z0 k) (p "device" "k" z k))
        (= z z0))))
  (defgenrule neqRl_indx
    (forall ((x indx)) (implies (fact neq x x) (false))))
  (defgenrule neqRl_strd
    (forall ((x strd)) (implies (fact neq x x) (false))))
  (defgenrule neqRl_mesg
    (forall ((x mesg)) (implies (fact neq x x) (false)))))

(defskeleton rule-strand-map
  (vars (k skey) (n text))
  (defstrand device 1 (k k))
  (defstrand marker 1 (n n))
  (defstrand owner 2 (k k))
  (precedes ((2 0) (0 0)))
  (non-orig k)
  (traces ((recv (enc "request" k))) ((send n))
    ((send (enc "request" k)) (recv (enc "reply" k))))
  (label 0)
  (unrealized (2 1))
  (maps ((0 1 2) ((k k) (n n))))
  (origs)
  (comment "1 in cohort - 1 not yet seen"))

(defskeleton rule-strand-map
  (vars (k skey) (n text))
  (defstrand marker 1 (n n))
  (defstrand owner 2 (k k))
  (defstrand device 2 (k k))
  (precedes ((1 0) (2 0)) ((2 1) (1 1)))
  (non-orig k)
  (rule one-device-per-key)
  (operation encryption-test (added-strand device 2) (enc "reply" k)
    (2 1))
  (strand-map 2 0 1)
  (traces ((send n)) ((send (enc "request" k)) (recv (enc "reply" k)))
    ((recv (enc "request" k)) (send (enc "reply" k))))
  (label 1)
  (parent 0)
  (realized)
  (shape)
  (maps ((2 0 1) ((k k) (n n))))
  (origs))

(comment "Nothing left to do")
