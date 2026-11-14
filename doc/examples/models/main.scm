;; File-inclusion example from input.tex. Run from the examples directory:
;; cpsa4 -o models/main.txt models/main.scm
(herald "File inclusion example")
(include "models/common.scm")

(defskeleton include-example
  (vars (x text))
  (defstrand sender 1 (x x)))
