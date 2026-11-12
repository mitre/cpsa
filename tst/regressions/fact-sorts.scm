;; Regression context: CPSA 4.4.9 allowed cross-sort witnesses in fact matching.
;; Required behavior: Respect strand, index, and algebra sorts when matching facts.

(herald "Fact sorts regressions")

;; cross-sort

(defprotocol fact-cross-sort-goal basic
  (defrole r
    (vars)
    (trace (send "hello"))))

;; The antecedent records marker(z), where z has sort strd.  The
;; conclusion asks for marker(x), where x has sort mesg.  In
;; order-sorted first-order semantics, a strand value cannot witness a
;; message-sorted existential.
(defgoal fact-cross-sort-goal
  (forall ((z strd))
    (implies
      (and
        (p "r" z 1)
        (fact marker z))
      (exists ((x mesg))
        (fact marker x)))))

;; controls

(defprotocol fact-same-sort-controls basic
  (defrole r
    (vars (m text))
    (trace (send m))))

;; strd -> strd: true
(defgoal fact-same-sort-controls
  (forall ((z strd))
    (implies
      (and (p "r" z 1) (fact strand-marker z))
      (exists ((w strd)) (fact strand-marker w)))))

;; text -> mesg: true because text is a subsort of mesg
(defgoal fact-same-sort-controls
  (forall ((z strd) (m text))
    (implies
      (and (p "r" z 1) (p "r" "m" z m) (fact message-marker m))
      (exists ((x mesg)) (fact message-marker x)))))

;; indx -> indx: true
(defgoal fact-same-sort-controls
  (forall ((z strd) (i indx))
    (implies
      (and (p "r" z 1) (fact index-marker i))
      (exists ((j indx)) (fact index-marker j)))))
