;; Protocol definitions shared by models/main.scm.
(defprotocol include-example basic
  (defrole sender
    (vars (x text))
    (trace (send x))))
