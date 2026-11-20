;;; Unified Model: forward secrecy
;;;
;;; Derived from the third active query of
;;; tst/diffie-hellman-examples/dhcr_um_forward_expr.scm. The protocol and
;;; secrecy query are unchanged. Two disclosure-reachability controls are added.
;;; The historical file's preliminary queries and inactive experiments are omitted.
;;;
;;; The initiator chooses fresh ephemeral x and receives the public value g^y.
;;; A regular responder chooses that fresh y and receives g^x. The initiator's
;;; session key is the hash of g^(l*l-b) and g^(x*y). Both static exponents are
;;; explicitly disclosed after the initiator's final send. Ephemeral exponents
;;; remain fresh and have no disclosure role in this model.
;;;
;;; ltx-gen generates, stores, and certifies a static exponent. ltx-disclose
;;; loads it, erases the stored value, and publishes the exponent in the clear.
;;;
;;; Query 1 adds a listener for the initiator's session key. A complete analysis
;;; with no shapes means the key cannot be learned in this modeled scenario.
;;; Queries 2 and 3 replace that listener with l and l-b, respectively. Each
;;; should have a shape: the exponents really can be disclosed, so query 1's
;;; empty result is not merely caused by an impossible disclosure scenario.
;;;
;;; Run from this directory:
;;;   cpsa4 -o dhcr_um_forward_secrecy.txt dhcr_um_forward_secrecy.scm +RTS -M1g -N2 -RTS
;;;   cpsa4graph -o dhcr_um_forward_secrecy.xhtml dhcr_um_forward_secrecy.txt
;;; Expected complete results: zero shapes, one shape, one shape.

(herald "Unified Model: forward secrecy" (bound 32) (limit 4000))

(defmacro (kcfa l gb x gy)
  (hash (exp gb l) (exp gy x)))

(defmacro (kcfb l ga y gx)
  (hash (exp ga l) (exp gx y)))

(defprotocol dhcr-um basic
  (defrole init
    (vars (l x rndx) (beta upsilon expt) (a b name) (na nb data) (priv-stor locn))
    (trace
     (load priv-stor (pv a l))
     (recv (sig (body b (exp (gen) beta) (pubk "sig" b))
		(privk "sig" b)))
     (send (cat na a b (exp (gen) x)))
     (recv (cat (exp (gen) upsilon)
		(enc na nb a b
		     (kcfa l (exp (gen) beta)
			   x (exp (gen) upsilon)))))
     (send nb)
     )
    (uniq-gen x)
    (uniq-orig na)
    (facts (ltx-of a l) (ltb-of b (exp (gen) beta)))
    (gen-st (pv a l)))

  (defrole resp
    (vars (l y rndx) (alpha chi expt) (a b name) (na nb data) (priv-stor locn))
    (trace
     (load priv-stor (pv b l))
     (recv (sig (body a (exp (gen) alpha) (pubk "sig" a))
		(privk "sig" a)))
     (recv (cat na a b (exp (gen) chi)))
     (send (cat (exp (gen) y)
		(enc na nb a b
		     (kcfb l (exp (gen) alpha)
			   y (exp (gen) chi)))))
     (recv nb)
     )
    (uniq-gen y)
    (uniq-orig nb)
    (facts (ltx-of b l) (ltb-of a (exp (gen) alpha)))
    (gen-st (pv b l)))

  (defrole ltx-gen
    (vars (self name) (l rndx)
	  (priv-stor locn) (ignore mesg))
    (trace
     (load priv-stor ignore)
     (stor priv-stor (pv self l))
     (send (sig (body self (exp (gen) l) (pubk "sig" self))
		(privk "sig" self))))
    (uniq-orig l)
    (facts (ltx-of self l)))

  (defrole ltx-disclose
    (vars (self name) (l rndx)
	  (priv-stor locn) (ignore mesg))
    (trace
     (load priv-stor (pv self l))
     (stor priv-stor "nil")
     (send l))
    (gen-st (pv self l))
    (facts (ltx-of self l)))

  (defrule fact-resp-neq0
    (forall
     ((z strd))
     (implies (and (p "resp" z 3)
		   (p "resp" "chi" z (one)))
	      (false))))

  (defrule fact-init-neq0
    (forall
     ((z strd))
     (implies (and (p "init" z 4)
		   (p "init" "upsilon" z (one)))
	      (false))))

  (defrule undisclosed-not-disclosed
    (forall
     ((z strd) (l rndx))
     (implies
      (and (fact undisclosed l)
	   (p "ltx-disclose" z 2)
	   (p "ltx-disclose" "l" z l))
      (false))))

  (lang (sig sign)
	(body (tuple 3))
	(pv (tuple 2))))

;;; 1. Session-key secrecy after static-exponent disclosure
(defskeleton dhcr-um
  (vars (l l-b x rndx) (y rndx) (a b name))
  (defstrand init 5 (l l) (beta l-b) (x x) (upsilon y) (a a) (b b))
  (defstrand resp 5 (l l-b) (chi x) (y y) (a a) (b b))
  (deflistener (kcfa l (exp (gen) l-b) x (exp (gen) y)))
  (defstrand ltx-disclose 3 (l l))
  (defstrand ltx-disclose 3 (l l-b))
  (precedes ((0 4) (4 0)) ((0 4) (3 0)))
  (facts (neq a b)))

;;; 2. Control: the initiator static exponent can be learned
(defskeleton dhcr-um
  (vars (l l-b x rndx) (y rndx) (a b name))
  (defstrand init 5 (l l) (beta l-b) (x x) (upsilon y) (a a) (b b))
  (defstrand resp 5 (l l-b) (chi x) (y y) (a a) (b b))
  (deflistener l)
  (defstrand ltx-disclose 3 (l l))
  (defstrand ltx-disclose 3 (l l-b))
  (precedes ((0 4) (4 0)) ((0 4) (3 0)))
  (facts (neq a b)))

;;; 3. Control: the peer static exponent can be learned
(defskeleton dhcr-um
  (vars (l l-b x rndx) (y rndx) (a b name))
  (defstrand init 5 (l l) (beta l-b) (x x) (upsilon y) (a a) (b b))
  (defstrand resp 5 (l l-b) (chi x) (y y) (a a) (b b))
  (deflistener l-b)
  (defstrand ltx-disclose 3 (l l))
  (defstrand ltx-disclose 3 (l l-b))
  (precedes ((0 4) (4 0)) ((0 4) (3 0)))
  (facts (neq a b)))
