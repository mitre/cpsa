(herald deorig-mesg)

;; CPSA-003 regression: both input skeletons must produce a shape.
;; The search must bind resp's received mesg variable to (enc z k),
;; rather than first binding it to z and then trying to fold z into
;; its own encryption.  The second input supplies the intended witness.

(defprotocol deorig-mesg basic
  (defrole init
    (vars (k akey) (x text))
    (trace (send (enc x k)) (recv x))
    (uniq-orig x)
    (non-orig (invk k)))
  (defrole resp
    (vars (x mesg) (y text))
    (trace (recv x) (send y))))

(defskeleton deorig-mesg (vars) (defstrand init 2))

(defskeleton deorig-mesg
  (vars (k akey) (z text))
  (defstrand init 2 (k k) (x z))
  (defstrand resp 2 (x (enc z k)) (y z))
  (precedes ((0 0) (1 0)) ((1 1) (0 1))))
