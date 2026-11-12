;; Regression context: CPSA 4.4.9 omitted direct-value deorigination alternatives.
;; Required behavior: Retain the direct-value augmentation and contraction repairs and controls.

(herald "Deorigination regressions")

;; augmentation

;;;  Deorig_simple:     Demonstrates the same incompleteness as
;;;                     deorig_contract, but with fewer messages.
;;;
;;;  This simply sets up the archetypal nonce test for an init strand
;;;  but the resp role is only a partial match for the test.  In particular,
;;;  it sends a different value than it receives.  The obvious shape is one
;;;  in which the resp strand sends the same value it receives, but this
;;;  shape was not found by CPSA 4.4.9.

(defprotocol deorig-simple basic
  (defrole init
    (vars (k akey) (x text))
    (trace (send (enc x k)) (recv x))
    (uniq-orig x)
    (non-orig (invk k)))
  (defrole resp
    (vars (k akey) (x y text))
    (trace (recv (enc x k)) (send y))))

(defskeleton deorig-simple
  (vars)
  (defstrand init 2))

(defskeleton deorig-simple
  (vars (k akey) (z text))
  (defstrand init 2 (k k) (x z))
  (defstrand resp 2 (k k) (x z) (y z))
  (precedes ((0 0) (1 0)) ((1 1) (0 1))))

;; contraction

;;;  Deorig_contract:  Demonstrates a subtle incompleteness.
;;;
;;;  Attempts to show that deorigination may be necessary
;;; even during non-augmentation steps, such as in a contraction.
;;;  The idea is to make for a situation in which a value will
;;; be originated on a strand but later a contraction will force
;;; that value to be one that is restricted, where deorigination
;;; can solve the problem. CPSA 4.4.9 omitted that deorigination
;;; alternative and eliminated the contraction from the cohort.

(defprotocol deorig-contract basic
  (defrole init (vars (k akey) (x1 x2 text))
     (trace
       (send (enc x1 k))
       (send (enc x2 k))
       (recv (enc x1 x2 k))
     )
     (uniq-orig x1 x2)
     (non-orig (invk k))
   )
   (defrole resp (vars (k akey) (y1 y2 y3 text))
     (trace
       (recv (enc y1 k))
       (recv (enc y2 k))
       (send (enc y1 y3 k))
     )
   )
)

(defskeleton deorig-contract
   (vars)
   (defstrand init 3)
)

(defskeleton deorig-contract
   (vars (k akey) (x1 x2 text))
   (defstrand init 3 (k k) (x1 x1) (x2 x2))
   (defstrand resp 3 (k k) (y1 x1) (y2 x2) (y3 x2))
   (precedes ((0 0) (1 0)) ((0 1) (1 1)) ((1 2) (0 2)))
)

;; contraction-controls

;; Four protocols, with seven input skeletons in total.
;; Expected shape existence by input skeleton, in file order:
;;   1. two-conflicts search:       yes
;;   2. two-conflicts witness:      yes
;;   3. unrepairable search:        no
;;   4. merged-uniques search:      no
;;   5. no-parent-origin search:    yes
;;   6. single-new-origin control:  yes
;;   7. no-parent-origin witness:   yes
;;
;; Shape existence is the assertion; exact shape counts are not specified.
;; The runner checks each input independently against these expectations
;; and compares its terminal shapes with the reviewed baseline.

;; --------------------------------------------------------------------
;; 1. Two conflicts requiring two reception refinements.
;;
;; Matching the seeded responder output to the initiator's final receive
;; forces b=x1 and c=x2. Both values then originate on the responder unless
;; earlier receptions are refined too: u=x1 and v=x2.
;; The reception tags distinguish the two required bindings.

(defprotocol deorig-two-conflicts basic
  (defrole init
    (vars (k akey) (x0 x1 x2 text))
    (trace
      (send (enc "first" x0 k))
      (send (enc "second" x1 k))
      (send (enc "third" x2 k))
      (recv (enc "reply" x0 x1 x2 k)))
    (uniq-orig x0 x1 x2)
    (non-orig (invk k)))
  (defrole resp
    (vars (k akey) (a u v b c text))
    (trace
      (recv (enc "first" a k))
      (recv (enc "second" u k))
      (recv (enc "third" v k))
      (send (enc "reply" a b c k)))))

;; Search: expect a shape corresponding to the witness below, with both
;; u=b=x1 and v=c=x2. x1 and x2 must originate only on init.
(defskeleton deorig-two-conflicts
  (vars (k akey) (x0 x1 x2 u v b c text))
  (defstrand init 4 (k k) (x0 x0) (x1 x1) (x2 x2))
  (defstrand resp 4 (k k) (a x0) (u u) (v v) (b b) (c c))
  (precedes ((0 0) (1 0)) ((1 3) (0 3))))

;; Explicit positive witness: expect a shape.
(defskeleton deorig-two-conflicts
  (vars (k akey) (x0 x1 x2 text))
  (defstrand init 4 (k k) (x0 x0) (x1 x1) (x2 x2))
  (defstrand resp 4 (k k) (a x0) (u x1) (v x2) (b x1) (c x2))
  (precedes
    ((0 0) (1 0)) ((0 1) (1 1)) ((0 2) (1 2)) ((1 3) (0 3))))

;; --------------------------------------------------------------------
;; 2. An unrepairable conflict.
;;
;; The responder has no reception for the "other" ciphertext containing
;; x1. Its only earlier received text is a, already bound to x0. Trying
;; a=x1 would identify two values originating at different init nodes.
;; The inverse key is unavailable, so the adversary cannot extract x1
;; from the "other" ciphertext to construct the reply independently.

(defprotocol deorig-unrepairable basic
  (defrole init
    (vars (k akey) (x0 x1 text))
    (trace
      (send (enc "first" x0 k))
      (send (enc "other" x1 k))
      (recv (enc "reply" x0 x1 k)))
    (uniq-orig x0 x1)
    (non-orig (invk k)))
  (defrole resp
    (vars (k akey) (a b text))
    (trace
      (recv (enc "first" a k))
      (send (enc "reply" a b k)))))

;; Expect no shape. In particular, do not accept a result in which x0
;; and x1 collapse or x1 also originates at the responder's send.
(defskeleton deorig-unrepairable
  (vars (k akey) (x0 x1 b text))
  (defstrand init 3 (k k) (x0 x0) (x1 x1))
  (defstrand resp 2 (k k) (a x0) (b b))
  (precedes ((0 0) (1 0)) ((1 1) (0 2))))

;; --------------------------------------------------------------------
;; 3. A substitution identifies two uniquely originating parent values.
;;
;; The seeded output is (enc "reply" x0 x1 k), whereas init requires
;; (enc "reply" x0 x0 k). Matching them forces x1=x0. Both original
;; origination nodes must be preserved, so this cannot be a valid
;; contraction. The "first"/"second" tags also prevent a new responder
;; from simply replaying the first ciphertext into both receptions.

(defprotocol deorig-merged-uniques basic
  (defrole init
    (vars (k akey) (x0 x1 text))
    (trace
      (send (enc "first" x0 k))
      (send (enc "second" x1 k))
      (recv (enc "reply" x0 x0 k)))
    (uniq-orig x0 x1)
    (non-orig (invk k)))
  (defrole resp
    (vars (k akey) (a b text))
    (trace
      (recv (enc "first" a k))
      (recv (enc "second" b k))
      (send (enc "reply" a b k)))))

;; Expect no shape. The helper must not discard either protected origin
;; to make the substitution x0=x1 appear acceptable.
(defskeleton deorig-merged-uniques
  (vars (k akey) (x0 x1 text))
  (defstrand init 3 (k k) (x0 x0) (x1 x1))
  (defstrand resp 3 (k k) (a x0) (b x1))
  (precedes ((0 0) (1 0)) ((0 1) (1 1)) ((1 2) (0 2))))

;; --------------------------------------------------------------------
;; 4. A unique declaration with no origination node in the parent.
;;
;; Initially u occurs only in the sink reception: (origs) has no node
;; for u. pen-non-orig prevents treating u as adversary-chosen merely
;; because the parent has not yet identified its honest origin.
;;
;; In the first search, source already sends b, and relay independently
;; sends b and c without receiving either. Matching relay's reply to
;; sink's reception identifies b=c=u. That creates two origins for u.
;; Refining relay's earlier reception to v=u eliminates its origin and
;; leaves source as the single permitted new origin.

(defprotocol deorig-no-parent-origin basic
  (defrole source
    (vars (k akey) (a text))
    (trace (send (enc "seed" a k))))
  (defrole relay
    (vars (k akey) (v b c text))
    (trace
      (recv (enc "seed" v k))
      (send (enc "reply" b c k))))
  (defrole sink
    (vars (k akey) (u text))
    (trace (recv (enc "reply" u u k)))
    (non-orig (invk k))))

;; Search: expect a shape with b=c=v=u and origination at source node 0.
;; In the parent, u is distinct from b, c, and v and has no origin.
(defskeleton deorig-no-parent-origin
  (vars (k akey) (u v b c text))
  (defstrand source 1 (k k) (a b))
  (defstrand relay 2 (k k) (v v) (b b) (c c))
  (defstrand sink 1 (k k) (u u))
  (precedes ((0 0) (1 0)) ((1 1) (2 0)))
  (uniq-orig u)
  (pen-non-orig u))

;; Single-new-origin control: relay already receives its output value.
;; Matching b=u should introduce only source's origin, which is allowed
;; despite there being no parent origin for u. Expect a shape.
(defskeleton deorig-no-parent-origin
  (vars (k akey) (u b text))
  (defstrand source 1 (k k) (a b))
  (defstrand relay 2 (k k) (v b) (b b) (c b))
  (defstrand sink 1 (k k) (u u))
  (precedes ((0 0) (1 0)) ((1 1) (2 0)))
  (uniq-orig u)
  (pen-non-orig u))

;; Explicit positive witness: expect a shape with u originating only
;; at source node 0. This checks that the intended execution is legal.
(defskeleton deorig-no-parent-origin
  (vars (k akey) (u text))
  (defstrand source 1 (k k) (a u))
  (defstrand relay 2 (k k) (v u) (b u) (c u))
  (defstrand sink 1 (k k) (u u))
  (precedes ((0 0) (1 0)) ((1 1) (2 0)))
  (uniq-orig u)
  (pen-non-orig u))
