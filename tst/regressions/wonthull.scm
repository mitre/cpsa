;; Regression context: CPSA 4.4.9 omitted one of the compatible responder shapes.
;; Required behavior: The original search produces both shapes; the explicit witness is realized.

(herald wonthull (bound 9))
;;; CPSA 4.4.9 omitted the second skeleton from the first search.
(defprotocol wonthull basic
  (defrole init (vars (a name) (x1 x2 x3 x4 text))
    (trace
      (send (cat (enc x1 x2 (pubk a)) (enc x3 x2 (pubk a))))
      (recv (enc "okay" x3 x4 (pubk a))))
    (uniq-orig x1 x2 x3)
    (non-orig (privk a)))
  (defrole resp (vars (a name) (y1 y2 y3 text))
    (trace (recv (enc y1 y2 (pubk a)))
           (send (enc "okay" y3 y1 (pubk a))))))

; CPSA 4.4.9 reported only one shape; this search must produce both.
(defskeleton wonthull (vars) (defstrand init 2))

; A compatible realized witness omitted by CPSA 4.4.9 (from tst/wonthull.scm).
(defskeleton wonthull
  (vars (a name) (n text) (x1 x2 x3 x4 text))
  (defstrand init 2 (a a) (x1 x1) (x2 x3) (x3 x3) (x4 x1))
  (defstrand resp 2 (a a) (y1 x1) (y2 x3) (y3 x3))
  (precedes ((0 0) (1 0)) ((1 1) (0 1))))
