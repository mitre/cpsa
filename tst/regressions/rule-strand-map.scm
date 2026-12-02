(herald rule-strand-map)

(defprotocol rule-strand-map basic
  (defrole device
    (vars (k skey))
    (trace (recv (enc "request" k)) (send (enc "reply" k))))
  (defrole owner
    (vars (k skey))
    (trace (send (enc "request" k)) (recv (enc "reply" k))))
  (defrole marker
    (vars (n text))
    (trace (send n)))
  (defrule one-device-per-key
    (forall ((z z0 strd) (k skey))
      (implies
        (and (p "device" z 1) (p "device" z0 1)
             (p "device" "k" z k) (p "device" "k" z0 k))
        (= z z0)))))

(defskeleton rule-strand-map
  (vars (k skey) (n text))
  (defstrand device 1 (k k))
  (defstrand marker 1 (n n))
  (defstrand owner 2 (k k))
  (precedes ((2 0) (0 0)))
  (non-orig k))
