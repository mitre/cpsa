;; Manual demonstration copied from tst/regressions/priority-fringe.scm.
;; Regression context: CPSA 4.4.9 reported an unrealized priority-zero skeleton as a shape.
;; Required behavior: Leave unsolved nodes unrealized and mark the result as fringe.

(herald "Priority fringe regressions")

;; priority-zero

(defprotocol priority-shape basic
  (defrole receiver
    (vars (secret text) (key skey))
    (trace
      (recv (enc secret key)))
    ;; The manual says a non-positive priority leaves this node unsolved.
    ;; It must not change the semantic fact that the node is unrealized.
    (non-orig key)
    (priority (0 0))))

(defskeleton priority-shape
  (vars (secret text) (key skey))
  (defstrand receiver 1 (secret secret) (key key)))

;; default-priority

(defprotocol priority-shape-control basic
  (defrole receiver
    (vars (secret text) (key skey))
    (trace
      (recv (enc secret key)))
    (non-orig key)))

(defskeleton priority-shape-control
  (vars (secret text) (key skey))
  (defstrand receiver 1 (secret secret) (key key)))
