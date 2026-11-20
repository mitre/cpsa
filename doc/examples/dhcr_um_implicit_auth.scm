;;; Unified Model: implicit authentication
;;;
;;; Derived from tst/diffie-hellman-examples/dhcr_um_implicit_auth.scm.
;;; The protocol and goal are unchanged; these comments explain the query.
;;;
;;; kcfa and kcfb hash a static DH shared value and an ephemeral DH shared
;;; value. The goal compares an initiator through its encrypted reception
;;; (height 4) with a responder through its encrypted transmission (height 4).
;;; They initially have independent peer identities and received public values.
;;;
;;; The fact eq premise, enforced by eq-means-=, requires their computed
;;; session keys to be equal. Both own static exponents and both received
;;; static exponents are assumed undisclosed; the two own static exponents
;;; are distinct, and the named parties' signing keys are uncompromised.
;;; The conclusion requires agreement on identities and static exponents.
;;; This is agreement between the two regular role instances sharing a key.
;;; See dhcr_um_forward_secrecy.scm for a session-key secrecy query.
;;;
;;; ltx-gen generates, stores, and certifies a static exponent. ltx-disclose
;;; erases it from storage before publishing it. The undisclosed facts rule
;;; out that disclosure for the exponents constrained by this goal.
;;;
;;; Run from this directory:
;;;   cpsa4 -o dhcr_um_implicit_auth.txt dhcr_um_implicit_auth.scm +RTS -M1g -N2 -RTS
;;;   cpsa4graph -o dhcr_um_implicit_auth.xhtml dhcr_um_implicit_auth.txt
;;; The herald enables goals-sat: successful branches can stop before
;;; realization and are marked satisfies-all. A successful complete run has
;;; no goal counterexamples or search-bound aborts; it need not contain shapes.

(herald "DHCR: unified model (UM) original"
	(bound 30)
	(limit 4000)
	(goals-sat)
)

(defmacro (kcfa l gb x gy)
  (hash (exp gb l) (exp gy x)))

(defmacro (kcfb l ga y gx)
  (hash (exp ga l) (exp gx y)))

(defprotocol dhcr-um basic
  (defrole init
    (vars (l x rndx) (beta eta expt) (a b name) (na nb data) (priv-stor locn))
    (trace
     (load priv-stor (pv a l))
     (recv (sig (body b (exp (gen) beta) (pubk "sig" b))
		(privk "sig" b)))
     (send (cat na a b (exp (gen) x)))
     (recv (cat (exp (gen) eta)
		(enc na nb a b
		     (kcfa l (exp (gen) beta)
			   x (exp (gen) eta)))))
     (send nb)
     )
    (uniq-gen x)
    (uniq-orig na)
    (facts (neq a b))
    ;; (facts (neq (exp (gen) eta) (gen)))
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
     (send "done")
     )
    (uniq-gen y)
    (uniq-orig nb)
    (facts (neq a b))
    ;;    (facts (neq (exp (gen) chi) (gen)))
    (gen-st (pv b l)))

  (defrole ltx-gen
    (vars (self name) (l rndx)
	  (priv-stor locn) (ignore mesg))
    (trace
     (load priv-stor ignore)
     (stor priv-stor (pv self l))
     (send (sig (body self (exp (gen) l) (pubk "sig" self))
		(privk "sig" self))))
    (uniq-orig l))

  (defrole ltx-disclose
    (vars (self name) (l rndx)
	  (priv-stor locn) (ignore mesg))
    (trace
     (load priv-stor (pv self l))
     (stor priv-stor "nil")
     (send l))
    (gen-st (pv self l)))

  (defrule undisclosed-not-disclosed
    (forall
     ((z strd) (l rndx))
     (implies
      (and (fact undisclosed l)
	  (p "ltx-disclose" z 2)
	  (p "ltx-disclose" "l" z l))
      (false))))

  (defrule eq-means-=
    (forall
     ((v1 v2 mesg))
     (implies
      (fact eq v1 v2)
      (= v1 v2))))

  (lang (sig sign)
	(body (tuple 3))
	(pv (tuple 2))))

;; Implicit authentication

(defgoal dhcr-um
  (forall
   ((zi zr strd) (ltxa ltxb x y rndx) (eta chi beta alpha expt)
    (a b a-0 b-0 name))
   (implies
    (and
     (p "init" zi 4)
     (p "init" "l" zi ltxa)
     (p "init" "beta" zi beta)
     (p "init" "x" zi x)
     (p "init" "eta" zi eta)
     (p "init" "a" zi a)
     (p "init" "b" zi b-0)

     (p "resp" zr 4)
     (p "resp" "l" zr ltxb)
     (p "resp" "alpha" zr alpha)
     (p "resp" "y" zr y)
     (p "resp" "chi" zr chi)
     (p "resp" "a" zr a-0)
     (p "resp" "b" zr b)
     (fact eq
	   (kcfa ltxa (exp (gen) beta)
		 x (exp (gen) eta))
	   (kcfb ltxb (exp (gen) alpha)
		 y (exp (gen) chi)))
     (non (privk "sig" b))
     (non (privk "sig" a))
     (fact neq ltxa ltxb)
     (fact undisclosed ltxa)
     (fact undisclosed beta)
     (fact undisclosed ltxb)
     (fact undisclosed alpha))
    (and
     (= a-0 a)
     (= b-0 b)
     (= beta ltxb)
     (= alpha ltxa)))))
