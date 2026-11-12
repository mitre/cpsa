
(herald "DH exponent fact cannot witness a strand fact"
  (algebra diffie-hellman))

(comment "CPSA 4.4.9")

(comment "All input read from tst/regressions/fact-sorts-dh.scm")

(defprotocol fact-dh-exponent-to-strand diffie-hellman
  (defrole r (vars (x rndx)) (trace (send (exp (gen) x))))
  (defgenrule neqRl_indx
    (forall ((x indx)) (implies (fact neq x x) (false))))
  (defgenrule neqRl_strd
    (forall ((x strd)) (implies (fact neq x x) (false))))
  (defgenrule neqRl_mesg
    (forall ((x mesg)) (implies (fact neq x x) (false)))))

(defskeleton fact-dh-exponent-to-strand
  (vars (x rndx))
  (defstrand r 1 (x x))
  (facts (dh-marker x))
  (goals
    (forall ((z strd) (x rndx))
      (implies (and (p "r" z 1) (p "r" "x" z x) (fact dh-marker x))
        (exists ((w strd)) (fact dh-marker w)))))
  (traces ((send (exp (gen) x))))
  (label 0)
  (realized)
  (shape)
  (satisfies (no (fact dh-marker w) (z 0) (x x)))
  (maps ((0) ((x x))))
  (origs))

(comment "Nothing left to do")
