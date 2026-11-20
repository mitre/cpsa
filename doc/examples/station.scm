;; Reconstructed for the manual from tst/sts.scm and tst/sts_non_role.scm.
;; The first protocol assumes fresh role exponents. The second puts
;; freshness assumptions in selected queries instead of in the roles.
;; Retains the original authentication, secrecy, and compromise scenarios.

;;; Station-to-Station: role-level versus query-level exponent freshness
;;;
;;; This file contains two models of the same exchange, with thirteen queries.
;;; In station-to-station, each role declares uniq-gen for its own exponent.
;;; In station-weak, the roles omit uniq-gen; queries supply selected assumptions.
;;; Declaring a variable rndx alone does not impose these freshness requirements.
;;;
;;; Queries 1-6 use station-to-station. The first two require the expected peer
;;; strands; queries 3/4 find no key-listener shapes. Query 5 shows that an honest
;;; exchange can complete and disclose both signing keys at the final role events.
;;; Query 6 adds a session-key listener to that disclosure scenario and has no
;;; shapes: disclosure of the signing keys does not disclose the DH session key.
;;;
;;; Queries 7-13 use station-weak. With both exponents constrained fresh,
;;; authentication queries 7/8 have the expected peer strands and secrecy query 9
;;; has no shapes. Queries 10/11 constrain only the POV's own exponent and each
;;; have two key-listener shapes. Queries 12/13 repeat the signing-key disclosure
;;; scenario with both exponents constrained fresh: one shape without the key
;;; listener, none with it. Signing-key disclosure is distinct from exponent
;;; disclosure; the protocol has no role that directly releases an exponent.
;;;
;;; Generate station.xhtml from the analyzer output to compare these results.

(herald "Station-to-station protocol" (bound 20))

(defprotocol station-to-station basic
  (defrole init
    (vars (x rndx) (eta expt) (a b name))
    (trace
     (send (exp (gen) x))
     (recv (cat (exp (gen) eta)
		(enc (enc (exp (gen) eta)
			  (exp (gen) x) (privk b))
		     (exp (exp (gen) eta) x))))
     (send (enc (enc (exp (gen) x)
		     (exp (gen) eta) (privk a))
		(exp (exp (gen) eta) x)))
     (send (privk a)))
    (uniq-gen x))
  (defrole resp
    (vars (y rndx) (chi expt) (a b name))
    (trace
     (recv (exp (gen) chi))
     (send (cat (exp (gen) y)
		(enc (enc (exp (gen) y)
			  (exp (gen) chi) (privk b))
		     (exp (exp (gen) chi) y))))
     (recv (enc (enc (exp (gen) chi)
		     (exp (gen) y) (privk a))
		(exp (exp (gen) chi) y)))
     (send (privk b)))
    (uniq-gen y)))

;;; 1. Initiator authentication; role-level freshness
(defskeleton station-to-station
  (vars (a b name))
  (defstrand init 3 (a a) (b b))
  (non-orig (privk b) (privk a))
)

;;; 2. Responder authentication; role-level freshness
(defskeleton station-to-station
  (vars (a b name))
  (defstrand resp 3 (a a) (b b))
  (non-orig (privk a) (privk b))
  )

;;; 3. Initiator session-key listener; role-level freshness (no shapes)
(defskeleton station-to-station
  (vars (a b name)(x y rndx) (eta expt))
  (defstrand init 3 (a a) (b b) (x x) (eta eta))
  (deflistener (exp (exp (gen) eta) x))
  (non-orig (privk b) (privk a))
)

;;; 4. Responder session-key listener; role-level freshness (no shapes)
(defskeleton station-to-station
  (vars (a b name) (x y rndx)(chi expt))
  (defstrand resp 3 (a a) (b b) (y y) (chi chi))
  (deflistener (exp (exp (gen) chi) y))
  (non-orig (privk a) (privk b))
)

;;; 5. Completed exchange and both signing-key disclosures (one shape)
(defskeleton station-to-station
  (vars (a b name) (x y rndx))
  (defstrand init 4 (a a) (b b) (eta y) (x x))
  (defstrand resp 4 (b b) (chi x) (y y))
  (precedes ((0 0) (1 0)) ((1 1) (0 1)))
  (uniq-orig (privk b) (privk a))
  )

;;; 6. Session-key listener with both signing-key disclosures (no shapes)
(defskeleton station-to-station
  (vars (a b name) (x y rndx))
  (defstrand init 4 (a a) (b b) (eta y) (x x))
  (defstrand resp 4 (b b) (chi x) (y y))
  (deflistener (exp (gen) (mul x y)))
  (precedes ((0 0) (1 0)) ((1 1) (0 1)))
  (uniq-orig (privk b) (privk a))
  )

;; Second model: freshness assumptions are query-specific.

(defprotocol station-weak basic
  (defrole init
    (vars (x rndx) (eta expt) (a b name))
    (trace
     (send (exp (gen) x))
     (recv (cat (exp (gen) eta)
		(enc (enc (exp (gen) eta)
			  (exp (gen) x) (privk b))
		     (exp (exp (gen) eta) x))))
     (send (enc (enc (exp (gen) x)
		     (exp (gen) eta) (privk a))
		(exp (exp (gen) eta) x)))
     (send (privk a)))
    ;; (uniq-gen x)
    )
  (defrole resp
    (vars (y rndx) (chi expt) (a b name))
    (trace
     (recv (exp (gen) chi))
     (send (cat (exp (gen) y)
		(enc (enc (exp (gen) y)
			  (exp (gen) chi) (privk b))
		     (exp (exp (gen) chi) y))))
     (recv (enc (enc (exp (gen) chi)
		     (exp (gen) y) (privk a))
		(exp (exp (gen) chi) y)))
     (send (privk b)))
    ;; (uniq-gen y)
    ))

;;; 7. Initiator authentication; both exponents constrained fresh
(defskeleton station-weak
  (vars (a b name) (x y rndx))
  (defstrand init 3 (a a) (b b) (x x) (eta y))
  (uniq-gen x y)
  (non-orig (privk b) (privk a))
)

;;; 8. Responder authentication; both exponents constrained fresh
(defskeleton station-weak
  (vars (a b name) (x y rndx))
  (defstrand resp 3 (a a) (b b) (y y) (chi x))
  (uniq-gen x y)
  (non-orig (privk a) (privk b))
  )

;;; 9. Initiator session-key listener; both exponents fresh (no shapes)
(defskeleton station-weak
  (vars (a b name) (x y rndx))
  (defstrand init 3 (a a) (b b) (x x) (eta y))
  (deflistener (exp (exp (gen) y) x))
  (uniq-gen x y)
  (non-orig (privk b) (privk a)))

;;; 10. Initiator session-key listener; only own exponent fresh (two shapes)
(defskeleton station-weak
  (vars (a b name) (x rndx) (eta expt))
  (defstrand init 3 (a a) (b b) (x x) (eta eta))
  (deflistener (exp (exp (gen) eta) x))
  (uniq-gen x)
  (non-orig (privk b) (privk a)))


;;; 11. Responder session-key listener; only own exponent fresh (two shapes)
(defskeleton station-weak
  (vars (a b name) (y rndx) (chi expt))
  (defstrand resp 3 (a a) (b b) (y y) (chi chi))
  (deflistener (exp (exp (gen) chi) y))
  (non-orig (privk a) (privk b))
  (uniq-gen y)
)

;;; 12. Completed exchange/signing-key disclosures; both exponents fresh
(defskeleton station-weak
  (vars (a b name) (x y rndx))
  (defstrand init 4 (a a) (b b) (eta y) (x x))
  (defstrand resp 4 (b b) (chi x) (y y))
  (precedes ((0 0) (1 0)) ((1 1) (0 1)))
  (uniq-gen x y)
  (uniq-orig (privk b) (privk a))
  )

;;; 13. Key listener with signing-key disclosures; both exponents fresh (no shapes)
(defskeleton station-weak 
  (vars (a b name) (x y rndx))
  (defstrand init 4 (a a) (b b) (eta y) (x x))
  (defstrand resp 4 (b b) (chi x) (y y))
  (deflistener (exp (gen) (mul x y)))
  (precedes ((0 0) (1 0)) ((1 1) (0 1)))
  (uniq-gen x y)
  (uniq-orig (privk b) (privk a))
  )
