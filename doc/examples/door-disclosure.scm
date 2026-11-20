;;; Adapted from the first model in tst/attest.scm for the manual's
;;; generalization and shape-comparison discussion.  The appraisal
;;; exchange is omitted; its conclusion that the door's private key
;;; is uncompromised is assumed directly in the point of view.
;;; The squealer has that private key but deliberately discloses k.

(herald "Door exchange with key disclosure")

(defprotocol door-disclosure basic
  (defrole person
    (vars (d p akey) (k skey) (t text))
    (trace
      (send (enc (enc k (invk p)) d))
      (recv (enc t k))
      (send t))
    (uniq-orig k))
  (defrole door
    (vars (d p akey) (k skey) (t text))
    (trace
      (recv (enc (enc k (invk p)) d))
      (send (enc t k))
      (recv t))
    (uniq-orig t))
  (defrole squealer
    (vars (d p akey) (k skey))
    (trace
      (recv (enc (enc k (invk p)) d))
      (send k))))

(defskeleton door-disclosure
  (vars (d p akey))
  (defstrand person 3 (d d) (p p))
  (non-orig (invk d) (invk p)))
