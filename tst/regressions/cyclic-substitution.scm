;; Regression context: CPSA 4.4.9 could hang while chasing transitive cyclic substitutions.
;; Required behavior: Reject both cyclic unifications and preserve the acyclic control shape.

(herald "Cyclic substitution regressions" (algebra basic) (limit 50))

;; channel-cycle

(defprotocol cycle-channel basic
  (defrole r
    (vars (m n mesg) (c data))
    (trace
      ;; Acquire the two general message variables before using them.
      (recv (cat m n))
      ;; This confidential send becomes an escape-set channel message for c.
      (send (cat "a" n) (cat c (cat "b" m)))
      ;; Solving this c test compares the whole channel message with the
      ;; confidential send above.
      (recv m (cat c n)))
    (uniq-orig c)))

(defskeleton cycle-channel
  (vars (m n mesg) (c data))
  (defstrand r 3 (m m) (n n) (c c))
  (uniq-orig c)
  (conf (cat "a" n)))

;; compound-cycle

(defprotocol cycle-channel-compound basic
  (defrole r
    (vars (m n mesg) (c data))
    (trace
      ;; Acquire the two general message variables before using them.
      (recv (cat m n))
      ;; This confidential send becomes an escape-set channel message for c.
      (send (cat (cat "a" n) (cat "b" m) (cat "a" n)) (cat c "payload"))
      ;; Channel unification creates m = (cat "a" n), n = (cat "b" m),
      ;; then revisits m before the exported unifier can check for cycles.
      (recv (cat m n m) (cat c "payload")))
    (uniq-orig c)))

(defskeleton cycle-channel-compound
  (vars (m n mesg) (c data))
  (defstrand r 3 (m m) (n n) (c c))
  (uniq-orig c)
  (conf (cat (cat "a" n) (cat "b" m) (cat "a" n))))

;; acyclic-control

(defprotocol cycle-channel-control basic
  (defrole r
    (vars (m n mesg) (c data))
    (trace
      (recv (cat m n))
      ;; Replacing m with a fixed tag breaks only the back edge.  The
      ;; channel match still binds m -> (cat "a" n).
      (send (cat "a" n) (cat c (cat "b" "fixed")))
      (recv m (cat c n)))
    (uniq-orig c)))

(defskeleton cycle-channel-control
  (vars (m n mesg) (c data))
  (defstrand r 3 (m m) (n n) (c c))
  (uniq-orig c)
  (conf (cat "a" n)))
