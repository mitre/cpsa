;; Regression context: CPSA 4.4.9 omitted a compatible responder shape.
;; Required behavior: Both the original search and the explicit witness produce a shape.

(herald incompleteness-example
  (comment "CPSA 4.4.9 omitted this compatible responder shape"))

(defprotocol incompleteness-example basic
  (defrole init (vars (k akey) (n text))
    (trace (send (enc n k)) (recv n))
    (uniq-orig n))
  (defrole resp (vars (k akey) (n1 n2 text))
    (trace (recv (enc n1 k)) (send n2))))

; CPSA 4.4.9 reported this input dead; the search must find its responder shape.
(defskeleton incompleteness-example
  (vars (k akey))
  (defstrand init 2 (k k))
  (non-orig (invk k)))

; A compatible realized witness that CPSA 4.4.9 omitted from the search above.
(defskeleton incompleteness-example
  (vars (k akey) (n text))
  (defstrand init 2 (k k) (n n))
  (defstrand resp 2 (k k) (n1 n) (n2 n))
  (precedes ((0 0) (1 0)) ((1 1) (0 1))))
