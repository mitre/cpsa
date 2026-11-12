;; Regression context: CPSA 4.4.9 rejected structured channel assumptions in rule conclusions.
;; Required behavior: Accept the structured auth/conf assumptions and their explicit controls.

(herald "Structured channels regressions")

;; conf

(defprotocol rule-compound-channel basic
  (defrole sender
    (vars (a b name))
    (trace
      (send (cat a b) (cat "payload" a b))))

  ;; Since CPSA 4.4.9, a channel position may be any message term.  This
  ;; rule therefore has a well-sorted structured-channel conclusion.
  (defrule structured-conf
    (forall ((z strd) (a b name))
      (implies
        (and
          (p "sender" z 1)
          (p "sender" "a" z a)
          (p "sender" "b" z b))
        (conf (cat a b))))))

(defskeleton rule-compound-channel
  (vars (a b name))
  (defstrand sender 1 (a a) (b b)))

;; conf-control

(defprotocol rule-compound-channel-control basic
  (defrole sender
    (vars (a b name))
    (trace
      (send (cat a b) (cat "payload" a b))))
  (defrule structured-conf
    (forall ((z strd) (a b name))
      (implies
        (and
          (p "sender" z 1)
          (p "sender" "a" z a)
          (p "sender" "b" z b))
        (conf (cat a b))))))

;; This is exactly the conclusion that the rule must add in the probe.
(defskeleton rule-compound-channel-control
  (vars (a b name))
  (defstrand sender 1 (a a) (b b))
  (conf (cat a b)))

;; auth

(defprotocol rule-compound-auth basic
  (defrole sender
    (vars (a b name))
    (trace
      (send (cat a b) (cat "payload" a b))))

  (defrule structured-auth
    (forall ((z strd) (a b name))
      (implies
        (and
          (p "sender" z 1)
          (p "sender" "a" z a)
          (p "sender" "b" z b))
        (auth (cat a b))))))

(defskeleton rule-compound-auth
  (vars (a b name))
  (defstrand sender 1 (a a) (b b)))

;; auth-control

(defprotocol rule-compound-auth-control basic
  (defrole sender
    (vars (a b name))
    (trace
      (send (cat a b) (cat "payload" a b))))
  (defrule structured-auth
    (forall ((z strd) (a b name))
      (implies
        (and
          (p "sender" z 1)
          (p "sender" "a" z a)
          (p "sender" "b" z b))
        (auth (cat a b))))))

(defskeleton rule-compound-auth-control
  (vars (a b name))
  (defstrand sender 1 (a a) (b b))
  (auth (cat a b)))
