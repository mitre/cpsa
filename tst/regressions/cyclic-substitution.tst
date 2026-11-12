
(herald "Cyclic substitution regressions" (algebra basic) (limit 50))

(comment "CPSA 4.4.9")

(comment "All input read from tst/regressions/cyclic-substitution.scm")

(comment "Step count limited to 50")

(defprotocol cycle-channel basic
  (defrole r
    (vars (m n mesg) (c data))
    (trace (recv (cat m n)) (send (cat "a" n) (cat c "b" m))
      (recv m (cat c n)))
    (uniq-orig c))
  (defgenrule neqRl_indx
    (forall ((x indx)) (implies (fact neq x x) (false))))
  (defgenrule neqRl_strd
    (forall ((x strd)) (implies (fact neq x x) (false))))
  (defgenrule neqRl_mesg
    (forall ((x mesg)) (implies (fact neq x x) (false)))))

(defskeleton cycle-channel
  (vars (m n mesg) (c data))
  (defstrand r 3 (m m) (n n) (c c))
  (uniq-orig c)
  (conf (cat "a" n))
  (traces
    ((recv (cat m n)) (send (cat "a" n) (cat c "b" m))
      (recv m (cat c n))))
  (label 0)
  (unrealized (0 2))
  (dead)
  (maps ((0) ((m m) (n n) (c c))))
  (origs (c (0 1)))
  (comment "empty cohort"))

(comment "Nothing left to do")

(defprotocol cycle-channel-compound basic
  (defrole r
    (vars (m n mesg) (c data))
    (trace (recv (cat m n))
      (send (cat (cat "a" n) (cat "b" m) "a" n) (cat c "payload"))
      (recv (cat m n m) (cat c "payload")))
    (uniq-orig c))
  (defgenrule neqRl_indx
    (forall ((x indx)) (implies (fact neq x x) (false))))
  (defgenrule neqRl_strd
    (forall ((x strd)) (implies (fact neq x x) (false))))
  (defgenrule neqRl_mesg
    (forall ((x mesg)) (implies (fact neq x x) (false)))))

(defskeleton cycle-channel-compound
  (vars (m n mesg) (c data))
  (defstrand r 3 (m m) (n n) (c c))
  (uniq-orig c)
  (conf (cat (cat "a" n) (cat "b" m) "a" n))
  (traces
    ((recv (cat m n))
      (send (cat (cat "a" n) (cat "b" m) "a" n) (cat c "payload"))
      (recv (cat m n m) (cat c "payload"))))
  (label 1)
  (unrealized (0 2))
  (dead)
  (maps ((0) ((m m) (n n) (c c))))
  (origs (c (0 1)))
  (comment "empty cohort"))

(comment "Nothing left to do")

(defprotocol cycle-channel-control basic
  (defrole r
    (vars (m n mesg) (c data))
    (trace (recv (cat m n)) (send (cat "a" n) (cat c "b" "fixed"))
      (recv m (cat c n)))
    (uniq-orig c))
  (defgenrule neqRl_indx
    (forall ((x indx)) (implies (fact neq x x) (false))))
  (defgenrule neqRl_strd
    (forall ((x strd)) (implies (fact neq x x) (false))))
  (defgenrule neqRl_mesg
    (forall ((x mesg)) (implies (fact neq x x) (false)))))

(defskeleton cycle-channel-control
  (vars (m n mesg) (c data))
  (defstrand r 3 (m m) (n n) (c c))
  (uniq-orig c)
  (conf (cat "a" n))
  (traces
    ((recv (cat m n)) (send (cat "a" n) (cat c "b" "fixed"))
      (recv m (cat c n))))
  (label 2)
  (unrealized (0 2))
  (maps ((0) ((m m) (n n) (c c))))
  (origs (c (0 1)))
  (comment "1 in cohort - 1 not yet seen"))

(defskeleton cycle-channel-control
  (vars (c data))
  (defstrand r 3 (m (cat "a" "b" "fixed")) (n (cat "b" "fixed")) (c c))
  (uniq-orig c)
  (conf (cat "a" "b" "fixed"))
  (operation nonce-test
    (contracted (m (cat "a" "b" "fixed")) (n (cat "b" "fixed"))) c (0 2)
    (ch-msg (cat "a" "b" "fixed") (cat c "b" "fixed")))
  (strand-map 0)
  (traces
    ((recv (cat (cat "a" "b" "fixed") "b" "fixed"))
      (send (cat "a" "b" "fixed") (cat c "b" "fixed"))
      (recv (cat "a" "b" "fixed") (cat c "b" "fixed"))))
  (label 3)
  (parent 2)
  (realized)
  (shape)
  (maps ((0) ((m (cat "a" "b" "fixed")) (n (cat "b" "fixed")) (c c))))
  (origs (c (0 1))))

(comment "Nothing left to do")
