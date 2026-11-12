;; Regression context: CPSA 4.4.9 allowed cross-sort witnesses in fact matching.
;; Required behavior: Respect strand, index, and algebra sorts when matching facts.

(herald "DH exponent fact cannot witness a strand fact" (algebra diffie-hellman))

(defprotocol fact-dh-exponent-to-strand diffie-hellman
  (defrole r
    (vars (x rndx))
    (trace
      (send (exp (gen) x)))))

;; The antecedent fact contains an algebra term: the role's random exponent.
;; The conclusion asks for a strand-valued argument to the same fact.  The
;; strand and exponent carriers are disjoint, so this conclusion is false.
(defgoal fact-dh-exponent-to-strand
  (forall ((z strd) (x rndx))
    (implies
      (and
        (p "r" z 1)
        (p "r" "x" z x)
        (fact dh-marker x))
      (exists ((w strd))
        (fact dh-marker w)))))
