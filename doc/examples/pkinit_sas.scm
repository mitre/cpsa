(herald "Kerberos PKINIT")

(comment "CPSA 4.5.0")
(comment "Coherent logic")

(comment "CPSA 4.5.0")

(comment "All input read from pkinit.scm")

(defprotocol pkinit-flawed basic
  (defrole client
    (vars (c t as name) (n2 n1 text) (tc tk tgt data) (k ak skey))
    (trace (send (cat (enc tc n2 (privk c)) c t n1))
      (recv
        (cat (enc (enc k n2 (privk as)) (pubk c)) c tgt
          (enc ak n1 tk t k))))
    (uniq-orig n2 n1))
  (defrole auth
    (vars (c t as name) (n2 n1 text) (tc tk tgt data) (k ak skey))
    (trace (recv (cat (enc tc n2 (privk c)) c t n1))
      (send
        (cat (enc (enc k n2 (privk as)) (pubk c)) c tgt
          (enc ak n1 tk t k))))
    (uniq-orig k ak))
  (defgenrule neqRl_indx
    (forall ((x indx)) (implies (fact neq x x) (false))))
  (defgenrule neqRl_strd
    (forall ((x strd)) (implies (fact neq x x) (false))))
  (defgenrule neqRl_mesg
    (forall ((x mesg)) (implies (fact neq x x) (false)))))

(defgoal pkinit-flawed
  (forall
    ((tc tk tgt data) (k ak skey) (n2 n1 text) (c as t name) (z strd))
    (implies
      (and (p "client" z 2) (p "client" "tc" z tc)
        (p "client" "tk" z tk) (p "client" "tgt" z tgt)
        (p "client" "k" z k) (p "client" "ak" z ak)
        (p "client" "n2" z n2) (p "client" "n1" z n1)
        (p "client" "c" z c) (p "client" "t" z t) (p "client" "as" z as)
        (non (privk c)) (non (privk as)) (uniq-at n2 z 0)
        (uniq-at n1 z 0))
      (exists
        ((tc-0 tk-0 tgt-0 data) (ak-0 skey) (n1-0 text) (c-0 t-0 name)
          (z-0 strd))
        (and (p "auth" z-0 2) (p "auth" "tc" z-0 tc-0)
          (p "auth" "tk" z-0 tk-0) (p "auth" "tgt" z-0 tgt-0)
          (p "auth" "k" z-0 k) (p "auth" "ak" z-0 ak-0)
          (p "auth" "n2" z-0 n2) (p "auth" "n1" z-0 n1-0)
          (p "auth" "c" z-0 c-0) (p "auth" "t" z-0 t-0)
          (p "auth" "as" z-0 as) (prec z 0 z-0 0) (prec z-0 1 z 1)
          (uniq-at k z-0 1) (uniq-at ak-0 z-0 1))))))

(defprotocol pkinit-fix1 basic
  (defrole client
    (vars (c t as name) (n2 n1 text) (tc tk tgt data) (k ak skey))
    (trace (send (cat (enc tc n2 (privk c)) c t n1))
      (recv
        (cat (enc (enc k n2 c (privk as)) (pubk c)) c tgt
          (enc ak n1 tk t k))))
    (uniq-orig n2 n1))
  (defrole auth
    (vars (c t as name) (n2 n1 text) (tc tk tgt data) (k ak skey))
    (trace (recv (cat (enc tc n2 (privk c)) c t n1))
      (send
        (cat (enc (enc k n2 c (privk as)) (pubk c)) c tgt
          (enc ak n1 tk t k))))
    (uniq-orig k ak))
  (defgenrule neqRl_indx
    (forall ((x indx)) (implies (fact neq x x) (false))))
  (defgenrule neqRl_strd
    (forall ((x strd)) (implies (fact neq x x) (false))))
  (defgenrule neqRl_mesg
    (forall ((x mesg)) (implies (fact neq x x) (false)))))

(defgoal pkinit-fix1
  (forall
    ((tc tk tgt data) (k ak skey) (n2 n1 text) (c as t name) (z strd))
    (implies
      (and (p "client" z 2) (p "client" "tc" z tc)
        (p "client" "tk" z tk) (p "client" "tgt" z tgt)
        (p "client" "k" z k) (p "client" "ak" z ak)
        (p "client" "n2" z n2) (p "client" "n1" z n1)
        (p "client" "c" z c) (p "client" "t" z t) (p "client" "as" z as)
        (non (privk c)) (non (privk as)) (uniq-at n2 z 0)
        (uniq-at n1 z 0))
      (exists ((tgt-0 data) (z-0 strd))
        (and (p "auth" z-0 2) (p "auth" "tc" z-0 tc)
          (p "auth" "tk" z-0 tk) (p "auth" "tgt" z-0 tgt-0)
          (p "auth" "k" z-0 k) (p "auth" "ak" z-0 ak)
          (p "auth" "n2" z-0 n2) (p "auth" "n1" z-0 n1)
          (p "auth" "c" z-0 c) (p "auth" "t" z-0 t)
          (p "auth" "as" z-0 as) (prec z 0 z-0 0) (prec z-0 1 z 1)
          (uniq-at k z-0 1) (uniq-at ak z-0 1))))))

(defprotocol pkinit-fix2 basic
  (defrole client
    (vars (c t as name) (n2 n1 text) (tc tk tgt data) (k ak skey))
    (trace (send (cat (enc tc n2 (privk c)) c t n1))
      (recv
        (cat
          (enc (enc k (hash (enc tc n2 (privk c)) c t n1) (privk as))
            (pubk c)) c tgt (enc ak n1 tk t k))))
    (uniq-orig n2 n1))
  (defrole auth
    (vars (c t as name) (n2 n1 text) (tc tk tgt data) (k ak skey))
    (trace (recv (cat (enc tc n2 (privk c)) c t n1))
      (send
        (cat
          (enc (enc k (hash (enc tc n2 (privk c)) c t n1) (privk as))
            (pubk c)) c tgt (enc ak n1 tk t k))))
    (uniq-orig k ak))
  (defgenrule neqRl_indx
    (forall ((x indx)) (implies (fact neq x x) (false))))
  (defgenrule neqRl_strd
    (forall ((x strd)) (implies (fact neq x x) (false))))
  (defgenrule neqRl_mesg
    (forall ((x mesg)) (implies (fact neq x x) (false)))))

(defgoal pkinit-fix2
  (forall
    ((tc tk tgt data) (k ak skey) (n2 n1 text) (c as t name) (z strd))
    (implies
      (and (p "client" z 2) (p "client" "tc" z tc)
        (p "client" "tk" z tk) (p "client" "tgt" z tgt)
        (p "client" "k" z k) (p "client" "ak" z ak)
        (p "client" "n2" z n2) (p "client" "n1" z n1)
        (p "client" "c" z c) (p "client" "t" z t) (p "client" "as" z as)
        (non (privk c)) (non (privk as)) (uniq-at n2 z 0)
        (uniq-at n1 z 0))
      (exists ((tgt-0 data) (z-0 strd))
        (and (p "auth" z-0 2) (p "auth" "tc" z-0 tc)
          (p "auth" "tk" z-0 tk) (p "auth" "tgt" z-0 tgt-0)
          (p "auth" "k" z-0 k) (p "auth" "ak" z-0 ak)
          (p "auth" "n2" z-0 n2) (p "auth" "n1" z-0 n1)
          (p "auth" "c" z-0 c) (p "auth" "t" z-0 t)
          (p "auth" "as" z-0 as) (prec z 0 z-0 0) (prec z-0 1 z 1)
          (uniq-at k z-0 1) (uniq-at ak z-0 1))))))
