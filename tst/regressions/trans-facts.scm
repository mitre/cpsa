;; Regression context: CPSA 4.4.9 confused user facts named trans with internal transitions.
;; Required behavior: Treat user trans facts as ordinary facts and retain them in output.

(herald "Trans facts regressions")

;; collision

(defprotocol trans-fact-collision basic
  (defrole writer
    (vars (l locn))
    (trace
      (stor l "value"))))

;; No role-level or skeleton-level fact named "trans" is declared.
;; In the documented fact semantics, the conclusion is therefore false.
;; CPSA 4.4.9 stored its private transition marker as an ordinary fact
;; named "trans", causing this application-level query to collide.
(defgoal trans-fact-collision
  (forall ((z strd))
    (implies
      (p "writer" z 1)
      (fact trans z (idx 0)))))

;; explicit-control

(defprotocol trans-fact-control basic
  (defrole writer
    (vars (l locn))
    (trace
      (stor l "value"))))

;; This is the same goal as the collision probe, except that its
;; uninterpreted fact uses a name that did not collide with CPSA 4.4.9 internals.
(defgoal trans-fact-control
  (forall ((z strd))
    (implies
      (p "writer" z 1)
      (fact application-trans z (idx 0)))))

;; display

(defprotocol trans-fact-hidden basic
  (defrole sender
    (vars (x text))
    (trace
      (send x))))

;; `trans` is a legal application fact name.  This fact is deliberately
;; unrelated to state and has ordinary message arguments.  A faithful
;; skeleton display must retain it because it is an assumption of the POV.
(defskeleton trans-fact-hidden
  (vars (x text))
  (defstrand sender 1 (x x))
  (facts (trans x "application-tag")))
