;; Reconstructed from or.scm with bidirectional long-term keys.
;; All executable forms differ only by ltk -> bltk and protocol renaming.
;; bltk(a,s) and bltk(s,a) denote the same key.
;;
;; The POV is a complete responder with a fresh nb and uncompromised long-term
;; keys. It does not require a, b, and s to be distinct. Current complete analysis
;; has seven shapes, versus five for or.scm. The two additional shapes use names
;; in both client and server positions; they are not session-key secrecy tests.
;; As a controlled comparison, adding (facts (neq a b) (neq a s) (neq b s)) to
;; a copy of the POV leaves one matching-exchange shape in either key model.
;;
;; Analyze this file and generate bltk_or.xhtml to inspect the results.
(herald "Otway-Rees Protocol"
	(comment "Standard version using variables of sort mesg"))

(defprotocol bltk-or basic
  (defrole init (vars (a b s name) (na text) (k skey) (m text))
    (trace
     (send (cat m a b (enc na m a b (bltk a s))))
     (recv (cat m (enc na k (bltk a s))))))
  (defrole resp
    (vars (a b s name) (nb text) (k skey) (m text) (x y mesg))
    (trace
     (recv (cat m a b x))
     (send (cat m a b x (enc nb m a b (bltk b s))))
     (recv (cat m y (enc nb k (bltk b s))))
     (send y)))
  (defrole serv (vars (a b s name) (na nb text) (k skey) (m text))
    (trace
     (recv (cat m a b (enc na m a b (bltk a s))
		(enc nb m a b (bltk b s))))
     (send (cat m (enc na k (bltk a s)) (enc nb k (bltk b s)))))
    (uniq-orig k)))

(defskeleton bltk-or
  (vars (nb text) (s a b name))
  (defstrand resp 4 (a a) (b b) (s s) (nb nb))
  (non-orig (bltk a s) (bltk b s))
  (uniq-orig nb))
