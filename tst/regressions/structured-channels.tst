
(herald "Structured channels regressions")

(comment "CPSA 4.5.0")

(comment "All input read from tst/regressions/structured-channels.scm")

(defprotocol rule-compound-channel basic
  (defrole sender
    (vars (a b name))
    (trace (send (cat a b) (cat "payload" a b))))
  (defrule structured-conf
    (forall ((z strd) (a b name))
      (implies
        (and (p "sender" z (idx 1)) (p "sender" "b" z b)
          (p "sender" "a" z a))
        (conf (cat a b)))))
  (defgenrule neqRl_indx
    (forall ((x indx)) (implies (fact neq x x) (false))))
  (defgenrule neqRl_strd
    (forall ((x strd)) (implies (fact neq x x) (false))))
  (defgenrule neqRl_mesg
    (forall ((x mesg)) (implies (fact neq x x) (false)))))

(defskeleton rule-compound-channel
  (vars (a b name))
  (defstrand sender 1 (a a) (b b))
  (traces ((send (cat a b) (cat "payload" a b))))
  (label 0)
  (realized)
  (maps ((0) ((a a) (b b))))
  (origs)
  (comment "Not closed under rules"))

(defskeleton rule-compound-channel
  (vars (a b name))
  (defstrand sender 1 (a a) (b b))
  (conf (cat a b))
  (rule structured-conf)
  (traces ((send (cat a b) (cat "payload" a b))))
  (label 1)
  (parent 0)
  (realized)
  (shape)
  (maps ((0) ((a a) (b b))))
  (origs))

(comment "Nothing left to do")

(defprotocol rule-compound-channel-control basic
  (defrole sender
    (vars (a b name))
    (trace (send (cat a b) (cat "payload" a b))))
  (defrule structured-conf
    (forall ((z strd) (a b name))
      (implies
        (and (p "sender" z (idx 1)) (p "sender" "b" z b)
          (p "sender" "a" z a))
        (conf (cat a b)))))
  (defgenrule neqRl_indx
    (forall ((x indx)) (implies (fact neq x x) (false))))
  (defgenrule neqRl_strd
    (forall ((x strd)) (implies (fact neq x x) (false))))
  (defgenrule neqRl_mesg
    (forall ((x mesg)) (implies (fact neq x x) (false)))))

(defskeleton rule-compound-channel-control
  (vars (a b name))
  (defstrand sender 1 (a a) (b b))
  (conf (cat a b))
  (traces ((send (cat a b) (cat "payload" a b))))
  (label 2)
  (realized)
  (shape)
  (maps ((0) ((a a) (b b))))
  (origs))

(comment "Nothing left to do")

(defprotocol rule-compound-auth basic
  (defrole sender
    (vars (a b name))
    (trace (send (cat a b) (cat "payload" a b))))
  (defrule structured-auth
    (forall ((z strd) (a b name))
      (implies
        (and (p "sender" z (idx 1)) (p "sender" "b" z b)
          (p "sender" "a" z a))
        (auth (cat a b)))))
  (defgenrule neqRl_indx
    (forall ((x indx)) (implies (fact neq x x) (false))))
  (defgenrule neqRl_strd
    (forall ((x strd)) (implies (fact neq x x) (false))))
  (defgenrule neqRl_mesg
    (forall ((x mesg)) (implies (fact neq x x) (false)))))

(defskeleton rule-compound-auth
  (vars (a b name))
  (defstrand sender 1 (a a) (b b))
  (traces ((send (cat a b) (cat "payload" a b))))
  (label 3)
  (realized)
  (maps ((0) ((a a) (b b))))
  (origs)
  (comment "Not closed under rules"))

(defskeleton rule-compound-auth
  (vars (a b name))
  (defstrand sender 1 (a a) (b b))
  (auth (cat a b))
  (rule structured-auth)
  (traces ((send (cat a b) (cat "payload" a b))))
  (label 4)
  (parent 3)
  (realized)
  (shape)
  (maps ((0) ((a a) (b b))))
  (origs))

(comment "Nothing left to do")

(defprotocol rule-compound-auth-control basic
  (defrole sender
    (vars (a b name))
    (trace (send (cat a b) (cat "payload" a b))))
  (defrule structured-auth
    (forall ((z strd) (a b name))
      (implies
        (and (p "sender" z (idx 1)) (p "sender" "b" z b)
          (p "sender" "a" z a))
        (auth (cat a b)))))
  (defgenrule neqRl_indx
    (forall ((x indx)) (implies (fact neq x x) (false))))
  (defgenrule neqRl_strd
    (forall ((x strd)) (implies (fact neq x x) (false))))
  (defgenrule neqRl_mesg
    (forall ((x mesg)) (implies (fact neq x x) (false)))))

(defskeleton rule-compound-auth-control
  (vars (a b name))
  (defstrand sender 1 (a a) (b b))
  (auth (cat a b))
  (traces ((send (cat a b) (cat "payload" a b))))
  (label 5)
  (realized)
  (shape)
  (maps ((0) ((a a) (b b))))
  (origs))

(comment "Nothing left to do")
