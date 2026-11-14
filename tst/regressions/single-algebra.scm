;; Ordinary and Diffie-Hellman protocols share the single basic algebra.
(herald "Single algebra controls")

(defprotocol ordinary basic
  (defrole sender
    (vars (x text))
    (trace (send x))))

(defskeleton ordinary
  (vars (x text))
  (defstrand sender 1 (x x)))

(defprotocol dh basic
  (defrole sender
    (vars (x rndx))
    (trace (send (exp (gen) x)))
    (uniq-gen x)))

(defskeleton dh
  (vars (x rndx))
  (defstrand sender 1 (x x)))
