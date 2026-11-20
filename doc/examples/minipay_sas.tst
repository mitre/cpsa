
(herald minipay (check-nonces) (bound 16) (limit 5000))

(comment "CPSA 4.5.0")

(comment "All input read from minipay_sas.scm")

(comment "Step count limited to 5000")

(comment "Strand count bounded at 16")

(comment "Nonces checked first")

(defprotocol minipay basic
  (defrole cust
    (vars (c m b name) (cost amount) (item merchandise)
      (merc-conf bank-conf btr mtr text) (account acct)
      (n ncb ncm data))
    (trace
      (send
        (enc n cost item merc-conf ncm (hash n (hash ncb bank-conf))
          (sign
            (order c m b cost
              (enc n cost account bank-conf ncb
                (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
            (privk "sig" c)) (pubk "enc" m)))
      (recv
        (sign
          (bconf (hash c m b n cost (hash n (hash ncm item merc-conf)))
            btr mtr) (privk "sig" b)))
      (recv
        (sign
          (mconf (hash c m b n item cost (hash n (hash ncb bank-conf)))
            btr mtr) (privk "sig" m))))
    (facts (neq n ncb) (neq n ncm) (neq ncm ncb)))
  (defrole merc
    (vars (c m b name) (cost amount) (item merchandise)
      (merc-conf btr mtr text) (n ncm data)
      (for-bank bank-conf-commit bank-conf-decommit mesg))
    (trace
      (recv
        (enc n cost item merc-conf ncm bank-conf-commit
          (sign (order c m b cost for-bank) (privk "sig" c))
          (pubk "enc" m)))
      (send
        (enc
          (payreq c m b (hash cost n) (hash ncm item merc-conf) mtr
            (cat (sign (order c m b cost for-bank) (privk "sig" c))
              for-bank)) (pubk "enc" b)))
      (recv
        (enc bank-conf-decommit
          (sign
            (bconf
              (hash c m b n cost (hash n (hash ncm item merc-conf))) btr
              mtr) (privk "sig" b)) (pubk "enc" m)))
      (send
        (sign
          (bconf (hash c m b n cost (hash n (hash ncm item merc-conf)))
            btr mtr) (privk "sig" b)))
      (send
        (sign
          (mconf (hash c m b n item cost (hash n bank-conf-decommit))
            btr mtr) (privk "sig" m))))
    (uniq-orig mtr))
  (defrole bank
    (vars (c m b name) (cost amount) (bank-conf btr mtr text)
      (merc-conf-decommit mesg) (account acct) (n ncb data))
    (trace
      (recv
        (enc
          (payreq c m b (hash cost n) merc-conf-decommit mtr
            (cat
              (sign
                (order c m b cost
                  (enc n cost account bank-conf ncb
                    (hash n merc-conf-decommit) (pubk "enc" b)))
                (privk "sig" c))
              (enc n cost account bank-conf ncb
                (hash n merc-conf-decommit) (pubk "enc" b))))
          (pubk "enc" b)))
      (send
        (enc (hash ncb bank-conf)
          (sign
            (bconf (hash c m b n cost (hash n merc-conf-decommit)) btr
              mtr) (privk "sig" b)) (pubk "enc" m))))
    (uniq-orig btr))
  (defrule cheq-merc-4
    (forall
      ((z strd) (n data) (bank-conf-decommit bank-conf-commit mesg))
      (implies
        (and (p "merc" z (idx 4)) (p "merc" "n" z n)
          (p "merc" "bank-conf-decommit" z bank-conf-decommit)
          (p "merc" "bank-conf-commit" z bank-conf-commit))
        (= bank-conf-commit (hash n bank-conf-decommit)))))
  (defgenrule neqRl_indx
    (forall ((x indx)) (implies (fact neq x x) (false))))
  (defgenrule neqRl_strd
    (forall ((x strd)) (implies (fact neq x x) (false))))
  (defgenrule neqRl_mesg
    (forall ((x mesg)) (implies (fact neq x x) (false))))
  (defgenrule fact-cust-neq2
    (forall ((z strd) (ncb n data))
      (implies
        (and (p "cust" z (idx 1)) (p "cust" "n" z n)
          (p "cust" "ncb" z ncb)) (fact neq n ncb))))
  (defgenrule fact-cust-neq1
    (forall ((z strd) (ncm n data))
      (implies
        (and (p "cust" z (idx 1)) (p "cust" "n" z n)
          (p "cust" "ncm" z ncm)) (fact neq n ncm))))
  (defgenrule fact-cust-neq0
    (forall ((z strd) (ncb ncm data))
      (implies
        (and (p "cust" z (idx 1)) (p "cust" "ncm" z ncm)
          (p "cust" "ncb" z ncb)) (fact neq ncm ncb))))
  (defgenrule neqRl_indx
    (forall ((x indx)) (implies (fact neq x x) (false))))
  (defgenrule neqRl_strd
    (forall ((x strd)) (implies (fact neq x x) (false))))
  (defgenrule neqRl_mesg
    (forall ((x mesg)) (implies (fact neq x x) (false))))
  (defgenrule fact-cust-neq2
    (forall ((z strd) (ncb n data))
      (implies
        (and (p "cust" z (idx 1)) (p "cust" "n" z n)
          (p "cust" "ncb" z ncb)) (fact neq n ncb))))
  (defgenrule fact-cust-neq1
    (forall ((z strd) (ncm n data))
      (implies
        (and (p "cust" z (idx 1)) (p "cust" "n" z n)
          (p "cust" "ncm" z ncm)) (fact neq n ncm))))
  (defgenrule fact-cust-neq0
    (forall ((z strd) (ncb ncm data))
      (implies
        (and (p "cust" z (idx 1)) (p "cust" "ncm" z ncm)
          (p "cust" "ncb" z ncb)) (fact neq ncm ncb))))
  (lang (acct atom) (amount atom) (merchandise atom) (sign sign)
    (order (tuple 5)) (bconf (tuple 3)) (mconf (tuple 3))
    (payreq (tuple 7))))

(defskeleton minipay
  (vars (account acct) (cost amount) (n ncb ncm data) (item merchandise)
    (merc-conf bank-conf btr mtr text) (c m b name))
  (defstrand cust 3 (account account) (cost cost) (n n) (ncb ncb)
    (ncm ncm) (item item) (merc-conf merc-conf) (bank-conf bank-conf)
    (btr btr) (mtr mtr) (c c) (m m) (b b))
  (non-orig (privk "enc" m) (privk "enc" b) (privk "sig" m)
    (privk "sig" b))
  (uniq-orig n)
  (goals
    (forall
      ((account acct) (cost amount) (n ncb ncm data) (item merchandise)
        (merc-conf bank-conf btr mtr text) (c m b name) (z strd))
      (implies
        (and (p "cust" z 3) (p "cust" "account" z account)
          (p "cust" "cost" z cost) (p "cust" "n" z n)
          (p "cust" "ncb" z ncb) (p "cust" "ncm" z ncm)
          (p "cust" "item" z item) (p "cust" "merc-conf" z merc-conf)
          (p "cust" "bank-conf" z bank-conf) (p "cust" "btr" z btr)
          (p "cust" "mtr" z mtr) (p "cust" "c" z c) (p "cust" "m" z m)
          (p "cust" "b" z b) (non (privk "enc" m)) (non (privk "enc" b))
          (non (privk "sig" m)) (non (privk "sig" b)) (uniq-at n z 0))
        (exists ((z-0 z-1 strd))
          (and (p "bank" z-0 2) (p "merc" z-1 5)
            (p "bank" "merc-conf-decommit" z-0
              (hash ncm item merc-conf))
            (p "bank" "account" z-0 account) (p "bank" "cost" z-0 cost)
            (p "bank" "n" z-0 n) (p "bank" "ncb" z-0 ncb)
            (p "bank" "bank-conf" z-0 bank-conf)
            (p "bank" "btr" z-0 btr) (p "bank" "mtr" z-0 mtr)
            (p "bank" "c" z-0 c) (p "bank" "m" z-0 m)
            (p "bank" "b" z-0 b)
            (p "merc" "for-bank" z-1
              (enc n cost account bank-conf ncb
                (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
            (p "merc" "bank-conf-commit" z-1
              (hash n (hash ncb bank-conf)))
            (p "merc" "bank-conf-decommit" z-1 (hash ncb bank-conf))
            (p "merc" "cost" z-1 cost) (p "merc" "n" z-1 n)
            (p "merc" "ncm" z-1 ncm) (p "merc" "item" z-1 item)
            (p "merc" "merc-conf" z-1 merc-conf)
            (p "merc" "btr" z-1 btr) (p "merc" "mtr" z-1 mtr)
            (p "merc" "c" z-1 c) (p "merc" "m" z-1 m)
            (p "merc" "b" z-1 b) (prec z 0 z-1 0) (prec z-0 1 z-1 2)
            (prec z-1 1 z-0 0) (prec z-1 3 z 1) (prec z-1 4 z 2)
            (uniq-at mtr z-1 1) (uniq-at btr z-0 1) (fact neq n ncb)
            (fact neq n ncm) (fact neq ncm ncb))))))
  (traces
    ((send
       (enc n cost item merc-conf ncm (hash n (hash ncb bank-conf))
         (sign
           (order c m b cost
             (enc n cost account bank-conf ncb
               (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
           (privk "sig" c)) (pubk "enc" m)))
      (recv
        (sign
          (bconf (hash c m b n cost (hash n (hash ncm item merc-conf)))
            btr mtr) (privk "sig" b)))
      (recv
        (sign
          (mconf (hash c m b n item cost (hash n (hash ncb bank-conf)))
            btr mtr) (privk "sig" m)))))
  (label 0)
  (unrealized (0 1) (0 2))
  (maps
    ((0)
      ((account account) (cost cost) (n n) (ncb ncb) (ncm ncm)
        (item item) (merc-conf merc-conf) (bank-conf bank-conf)
        (btr btr) (mtr mtr) (c c) (m m) (b b))))
  (origs (n (0 0)))
  (comment "Not closed under rules"))

(defskeleton minipay
  (vars (account acct) (cost amount) (n ncb ncm data) (item merchandise)
    (merc-conf bank-conf btr mtr text) (c m b name))
  (defstrand cust 3 (account account) (cost cost) (n n) (ncb ncb)
    (ncm ncm) (item item) (merc-conf merc-conf) (bank-conf bank-conf)
    (btr btr) (mtr mtr) (c c) (m m) (b b))
  (non-orig (privk "enc" m) (privk "enc" b) (privk "sig" m)
    (privk "sig" b))
  (uniq-orig n)
  (facts (neq n ncb) (neq n ncm) (neq ncm ncb))
  (goals
    (forall
      ((account acct) (cost amount) (n ncb ncm data) (item merchandise)
        (merc-conf bank-conf btr mtr text) (c m b name) (z strd))
      (implies
        (and (p "cust" z 3) (p "cust" "account" z account)
          (p "cust" "cost" z cost) (p "cust" "n" z n)
          (p "cust" "ncb" z ncb) (p "cust" "ncm" z ncm)
          (p "cust" "item" z item) (p "cust" "merc-conf" z merc-conf)
          (p "cust" "bank-conf" z bank-conf) (p "cust" "btr" z btr)
          (p "cust" "mtr" z mtr) (p "cust" "c" z c) (p "cust" "m" z m)
          (p "cust" "b" z b) (non (privk "enc" m)) (non (privk "enc" b))
          (non (privk "sig" m)) (non (privk "sig" b)) (uniq-at n z 0))
        (exists ((z-0 z-1 strd))
          (and (p "bank" z-0 2) (p "merc" z-1 5)
            (p "bank" "merc-conf-decommit" z-0
              (hash ncm item merc-conf))
            (p "bank" "account" z-0 account) (p "bank" "cost" z-0 cost)
            (p "bank" "n" z-0 n) (p "bank" "ncb" z-0 ncb)
            (p "bank" "bank-conf" z-0 bank-conf)
            (p "bank" "btr" z-0 btr) (p "bank" "mtr" z-0 mtr)
            (p "bank" "c" z-0 c) (p "bank" "m" z-0 m)
            (p "bank" "b" z-0 b)
            (p "merc" "for-bank" z-1
              (enc n cost account bank-conf ncb
                (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
            (p "merc" "bank-conf-commit" z-1
              (hash n (hash ncb bank-conf)))
            (p "merc" "bank-conf-decommit" z-1 (hash ncb bank-conf))
            (p "merc" "cost" z-1 cost) (p "merc" "n" z-1 n)
            (p "merc" "ncm" z-1 ncm) (p "merc" "item" z-1 item)
            (p "merc" "merc-conf" z-1 merc-conf)
            (p "merc" "btr" z-1 btr) (p "merc" "mtr" z-1 mtr)
            (p "merc" "c" z-1 c) (p "merc" "m" z-1 m)
            (p "merc" "b" z-1 b) (prec z 0 z-1 0) (prec z-0 1 z-1 2)
            (prec z-1 1 z-0 0) (prec z-1 3 z 1) (prec z-1 4 z 2)
            (uniq-at mtr z-1 1) (uniq-at btr z-0 1) (fact neq n ncb)
            (fact neq n ncm) (fact neq ncm ncb))))))
  (rule fact-cust-neq0 fact-cust-neq1 fact-cust-neq2)
  (traces
    ((send
       (enc n cost item merc-conf ncm (hash n (hash ncb bank-conf))
         (sign
           (order c m b cost
             (enc n cost account bank-conf ncb
               (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
           (privk "sig" c)) (pubk "enc" m)))
      (recv
        (sign
          (bconf (hash c m b n cost (hash n (hash ncm item merc-conf)))
            btr mtr) (privk "sig" b)))
      (recv
        (sign
          (mconf (hash c m b n item cost (hash n (hash ncb bank-conf)))
            btr mtr) (privk "sig" m)))))
  (label 1)
  (parent 0)
  (unrealized (0 1) (0 2))
  (maps
    ((0)
      ((account account) (cost cost) (n n) (ncb ncb) (ncm ncm)
        (item item) (merc-conf merc-conf) (bank-conf bank-conf)
        (btr btr) (mtr mtr) (c c) (m m) (b b))))
  (origs (n (0 0)))
  (comment "1 in cohort - 1 not yet seen"))

(defskeleton minipay
  (vars (account account-0 acct) (cost amount) (n ncb ncm ncb-0 data)
    (item merchandise) (merc-conf bank-conf btr mtr bank-conf-0 text)
    (c m b name))
  (defstrand cust 3 (account account) (cost cost) (n n) (ncb ncb)
    (ncm ncm) (item item) (merc-conf merc-conf) (bank-conf bank-conf)
    (btr btr) (mtr mtr) (c c) (m m) (b b))
  (defstrand bank 2 (merc-conf-decommit (hash ncm item merc-conf))
    (account account-0) (cost cost) (n n) (ncb ncb-0)
    (bank-conf bank-conf-0) (btr btr) (mtr mtr) (c c) (m m) (b b))
  (precedes ((0 0) (1 0)) ((1 1) (0 1)))
  (non-orig (privk "enc" m) (privk "enc" b) (privk "sig" m)
    (privk "sig" b))
  (uniq-orig n btr)
  (facts (neq n ncb) (neq n ncm) (neq ncm ncb))
  (goals
    (forall
      ((account acct) (cost amount) (n ncb ncm data) (item merchandise)
        (merc-conf bank-conf btr mtr text) (c m b name) (z strd))
      (implies
        (and (p "cust" z 3) (p "cust" "account" z account)
          (p "cust" "cost" z cost) (p "cust" "n" z n)
          (p "cust" "ncb" z ncb) (p "cust" "ncm" z ncm)
          (p "cust" "item" z item) (p "cust" "merc-conf" z merc-conf)
          (p "cust" "bank-conf" z bank-conf) (p "cust" "btr" z btr)
          (p "cust" "mtr" z mtr) (p "cust" "c" z c) (p "cust" "m" z m)
          (p "cust" "b" z b) (non (privk "enc" m)) (non (privk "enc" b))
          (non (privk "sig" m)) (non (privk "sig" b)) (uniq-at n z 0))
        (exists ((z-0 z-1 strd))
          (and (p "bank" z-0 2) (p "merc" z-1 5)
            (p "bank" "merc-conf-decommit" z-0
              (hash ncm item merc-conf))
            (p "bank" "account" z-0 account) (p "bank" "cost" z-0 cost)
            (p "bank" "n" z-0 n) (p "bank" "ncb" z-0 ncb)
            (p "bank" "bank-conf" z-0 bank-conf)
            (p "bank" "btr" z-0 btr) (p "bank" "mtr" z-0 mtr)
            (p "bank" "c" z-0 c) (p "bank" "m" z-0 m)
            (p "bank" "b" z-0 b)
            (p "merc" "for-bank" z-1
              (enc n cost account bank-conf ncb
                (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
            (p "merc" "bank-conf-commit" z-1
              (hash n (hash ncb bank-conf)))
            (p "merc" "bank-conf-decommit" z-1 (hash ncb bank-conf))
            (p "merc" "cost" z-1 cost) (p "merc" "n" z-1 n)
            (p "merc" "ncm" z-1 ncm) (p "merc" "item" z-1 item)
            (p "merc" "merc-conf" z-1 merc-conf)
            (p "merc" "btr" z-1 btr) (p "merc" "mtr" z-1 mtr)
            (p "merc" "c" z-1 c) (p "merc" "m" z-1 m)
            (p "merc" "b" z-1 b) (prec z 0 z-1 0) (prec z-0 1 z-1 2)
            (prec z-1 1 z-0 0) (prec z-1 3 z 1) (prec z-1 4 z 2)
            (uniq-at mtr z-1 1) (uniq-at btr z-0 1) (fact neq n ncb)
            (fact neq n ncm) (fact neq ncm ncb))))))
  (operation encryption-test (added-strand bank 2)
    (sign
      (bconf (hash c m b n cost (hash n (hash ncm item merc-conf))) btr
        mtr) (privk "sig" b)) (0 1))
  (strand-map 0)
  (traces
    ((send
       (enc n cost item merc-conf ncm (hash n (hash ncb bank-conf))
         (sign
           (order c m b cost
             (enc n cost account bank-conf ncb
               (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
           (privk "sig" c)) (pubk "enc" m)))
      (recv
        (sign
          (bconf (hash c m b n cost (hash n (hash ncm item merc-conf)))
            btr mtr) (privk "sig" b)))
      (recv
        (sign
          (mconf (hash c m b n item cost (hash n (hash ncb bank-conf)))
            btr mtr) (privk "sig" m))))
    ((recv
       (enc
         (payreq c m b (hash cost n) (hash ncm item merc-conf) mtr
           (cat
             (sign
               (order c m b cost
                 (enc n cost account-0 bank-conf-0 ncb-0
                   (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
               (privk "sig" c))
             (enc n cost account-0 bank-conf-0 ncb-0
               (hash n (hash ncm item merc-conf)) (pubk "enc" b))))
         (pubk "enc" b)))
      (send
        (enc (hash ncb-0 bank-conf-0)
          (sign
            (bconf
              (hash c m b n cost (hash n (hash ncm item merc-conf))) btr
              mtr) (privk "sig" b)) (pubk "enc" m)))))
  (label 2)
  (parent 1)
  (unrealized (0 1) (0 2) (1 0))
  (maps
    ((0)
      ((account account) (cost cost) (n n) (ncb ncb) (ncm ncm)
        (item item) (merc-conf merc-conf) (bank-conf bank-conf)
        (btr btr) (mtr mtr) (c c) (m m) (b b))))
  (comment "1 in cohort - 1 not yet seen"))

(defskeleton minipay
  (vars (account account-0 acct) (cost amount) (n ncb ncm ncb-0 data)
    (item merchandise)
    (merc-conf bank-conf btr mtr bank-conf-0 mtr-0 text) (c m b name))
  (defstrand cust 3 (account account) (cost cost) (n n) (ncb ncb)
    (ncm ncm) (item item) (merc-conf merc-conf) (bank-conf bank-conf)
    (btr btr) (mtr mtr) (c c) (m m) (b b))
  (defstrand bank 2 (merc-conf-decommit (hash ncm item merc-conf))
    (account account-0) (cost cost) (n n) (ncb ncb-0)
    (bank-conf bank-conf-0) (btr btr) (mtr mtr) (c c) (m m) (b b))
  (defstrand merc 2
    (for-bank
      (enc n cost account bank-conf ncb
        (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
    (bank-conf-commit (hash n (hash ncb bank-conf))) (cost cost) (n n)
    (ncm ncm) (item item) (merc-conf merc-conf) (mtr mtr-0) (c c) (m m)
    (b b))
  (precedes ((0 0) (2 0)) ((1 1) (0 1)) ((2 1) (1 0)))
  (non-orig (privk "enc" m) (privk "enc" b) (privk "sig" m)
    (privk "sig" b))
  (uniq-orig n btr mtr-0)
  (facts (neq n ncb) (neq n ncm) (neq ncm ncb))
  (goals
    (forall
      ((account acct) (cost amount) (n ncb ncm data) (item merchandise)
        (merc-conf bank-conf btr mtr text) (c m b name) (z strd))
      (implies
        (and (p "cust" z 3) (p "cust" "account" z account)
          (p "cust" "cost" z cost) (p "cust" "n" z n)
          (p "cust" "ncb" z ncb) (p "cust" "ncm" z ncm)
          (p "cust" "item" z item) (p "cust" "merc-conf" z merc-conf)
          (p "cust" "bank-conf" z bank-conf) (p "cust" "btr" z btr)
          (p "cust" "mtr" z mtr) (p "cust" "c" z c) (p "cust" "m" z m)
          (p "cust" "b" z b) (non (privk "enc" m)) (non (privk "enc" b))
          (non (privk "sig" m)) (non (privk "sig" b)) (uniq-at n z 0))
        (exists ((z-0 z-1 strd))
          (and (p "bank" z-0 2) (p "merc" z-1 5)
            (p "bank" "merc-conf-decommit" z-0
              (hash ncm item merc-conf))
            (p "bank" "account" z-0 account) (p "bank" "cost" z-0 cost)
            (p "bank" "n" z-0 n) (p "bank" "ncb" z-0 ncb)
            (p "bank" "bank-conf" z-0 bank-conf)
            (p "bank" "btr" z-0 btr) (p "bank" "mtr" z-0 mtr)
            (p "bank" "c" z-0 c) (p "bank" "m" z-0 m)
            (p "bank" "b" z-0 b)
            (p "merc" "for-bank" z-1
              (enc n cost account bank-conf ncb
                (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
            (p "merc" "bank-conf-commit" z-1
              (hash n (hash ncb bank-conf)))
            (p "merc" "bank-conf-decommit" z-1 (hash ncb bank-conf))
            (p "merc" "cost" z-1 cost) (p "merc" "n" z-1 n)
            (p "merc" "ncm" z-1 ncm) (p "merc" "item" z-1 item)
            (p "merc" "merc-conf" z-1 merc-conf)
            (p "merc" "btr" z-1 btr) (p "merc" "mtr" z-1 mtr)
            (p "merc" "c" z-1 c) (p "merc" "m" z-1 m)
            (p "merc" "b" z-1 b) (prec z 0 z-1 0) (prec z-0 1 z-1 2)
            (prec z-1 1 z-0 0) (prec z-1 3 z 1) (prec z-1 4 z 2)
            (uniq-at mtr z-1 1) (uniq-at btr z-0 1) (fact neq n ncb)
            (fact neq n ncm) (fact neq ncm ncb))))))
  (operation nonce-test (added-strand merc 2) n (1 0)
    (enc n cost item merc-conf ncm (hash n (hash ncb bank-conf))
      (sign
        (order c m b cost
          (enc n cost account bank-conf ncb
            (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
        (privk "sig" c)) (pubk "enc" m)))
  (strand-map 0 1)
  (traces
    ((send
       (enc n cost item merc-conf ncm (hash n (hash ncb bank-conf))
         (sign
           (order c m b cost
             (enc n cost account bank-conf ncb
               (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
           (privk "sig" c)) (pubk "enc" m)))
      (recv
        (sign
          (bconf (hash c m b n cost (hash n (hash ncm item merc-conf)))
            btr mtr) (privk "sig" b)))
      (recv
        (sign
          (mconf (hash c m b n item cost (hash n (hash ncb bank-conf)))
            btr mtr) (privk "sig" m))))
    ((recv
       (enc
         (payreq c m b (hash cost n) (hash ncm item merc-conf) mtr
           (cat
             (sign
               (order c m b cost
                 (enc n cost account-0 bank-conf-0 ncb-0
                   (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
               (privk "sig" c))
             (enc n cost account-0 bank-conf-0 ncb-0
               (hash n (hash ncm item merc-conf)) (pubk "enc" b))))
         (pubk "enc" b)))
      (send
        (enc (hash ncb-0 bank-conf-0)
          (sign
            (bconf
              (hash c m b n cost (hash n (hash ncm item merc-conf))) btr
              mtr) (privk "sig" b)) (pubk "enc" m))))
    ((recv
       (enc n cost item merc-conf ncm (hash n (hash ncb bank-conf))
         (sign
           (order c m b cost
             (enc n cost account bank-conf ncb
               (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
           (privk "sig" c)) (pubk "enc" m)))
      (send
        (enc
          (payreq c m b (hash cost n) (hash ncm item merc-conf) mtr-0
            (cat
              (sign
                (order c m b cost
                  (enc n cost account bank-conf ncb
                    (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
                (privk "sig" c))
              (enc n cost account bank-conf ncb
                (hash n (hash ncm item merc-conf)) (pubk "enc" b))))
          (pubk "enc" b)))))
  (label 3)
  (parent 2)
  (unrealized (0 1) (0 2) (1 0))
  (maps
    ((0)
      ((account account) (cost cost) (n n) (ncb ncb) (ncm ncm)
        (item item) (merc-conf merc-conf) (bank-conf bank-conf)
        (btr btr) (mtr mtr) (c c) (m m) (b b))))
  (comment "1 in cohort - 1 not yet seen"))

(defskeleton minipay
  (vars (account acct) (cost amount) (n ncb ncm data) (item merchandise)
    (merc-conf bank-conf btr mtr text) (c m b name))
  (defstrand cust 3 (account account) (cost cost) (n n) (ncb ncb)
    (ncm ncm) (item item) (merc-conf merc-conf) (bank-conf bank-conf)
    (btr btr) (mtr mtr) (c c) (m m) (b b))
  (defstrand bank 2 (merc-conf-decommit (hash ncm item merc-conf))
    (account account) (cost cost) (n n) (ncb ncb) (bank-conf bank-conf)
    (btr btr) (mtr mtr) (c c) (m m) (b b))
  (defstrand merc 2
    (for-bank
      (enc n cost account bank-conf ncb
        (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
    (bank-conf-commit (hash n (hash ncb bank-conf))) (cost cost) (n n)
    (ncm ncm) (item item) (merc-conf merc-conf) (mtr mtr) (c c) (m m)
    (b b))
  (precedes ((0 0) (2 0)) ((1 1) (0 1)) ((2 1) (1 0)))
  (non-orig (privk "enc" m) (privk "enc" b) (privk "sig" m)
    (privk "sig" b))
  (uniq-orig n btr mtr)
  (facts (neq n ncb) (neq n ncm) (neq ncm ncb))
  (goals
    (forall
      ((account acct) (cost amount) (n ncb ncm data) (item merchandise)
        (merc-conf bank-conf btr mtr text) (c m b name) (z strd))
      (implies
        (and (p "cust" z 3) (p "cust" "account" z account)
          (p "cust" "cost" z cost) (p "cust" "n" z n)
          (p "cust" "ncb" z ncb) (p "cust" "ncm" z ncm)
          (p "cust" "item" z item) (p "cust" "merc-conf" z merc-conf)
          (p "cust" "bank-conf" z bank-conf) (p "cust" "btr" z btr)
          (p "cust" "mtr" z mtr) (p "cust" "c" z c) (p "cust" "m" z m)
          (p "cust" "b" z b) (non (privk "enc" m)) (non (privk "enc" b))
          (non (privk "sig" m)) (non (privk "sig" b)) (uniq-at n z 0))
        (exists ((z-0 z-1 strd))
          (and (p "bank" z-0 2) (p "merc" z-1 5)
            (p "bank" "merc-conf-decommit" z-0
              (hash ncm item merc-conf))
            (p "bank" "account" z-0 account) (p "bank" "cost" z-0 cost)
            (p "bank" "n" z-0 n) (p "bank" "ncb" z-0 ncb)
            (p "bank" "bank-conf" z-0 bank-conf)
            (p "bank" "btr" z-0 btr) (p "bank" "mtr" z-0 mtr)
            (p "bank" "c" z-0 c) (p "bank" "m" z-0 m)
            (p "bank" "b" z-0 b)
            (p "merc" "for-bank" z-1
              (enc n cost account bank-conf ncb
                (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
            (p "merc" "bank-conf-commit" z-1
              (hash n (hash ncb bank-conf)))
            (p "merc" "bank-conf-decommit" z-1 (hash ncb bank-conf))
            (p "merc" "cost" z-1 cost) (p "merc" "n" z-1 n)
            (p "merc" "ncm" z-1 ncm) (p "merc" "item" z-1 item)
            (p "merc" "merc-conf" z-1 merc-conf)
            (p "merc" "btr" z-1 btr) (p "merc" "mtr" z-1 mtr)
            (p "merc" "c" z-1 c) (p "merc" "m" z-1 m)
            (p "merc" "b" z-1 b) (prec z 0 z-1 0) (prec z-0 1 z-1 2)
            (prec z-1 1 z-0 0) (prec z-1 3 z 1) (prec z-1 4 z 2)
            (uniq-at mtr z-1 1) (uniq-at btr z-0 1) (fact neq n ncb)
            (fact neq n ncm) (fact neq ncm ncb))))))
  (operation nonce-test
    (contracted (mtr-0 mtr) (bank-conf-0 bank-conf) (account-0 account)
      (ncb-0 ncb)) n (1 0)
    (enc n cost item merc-conf ncm (hash n (hash ncb bank-conf))
      (sign
        (order c m b cost
          (enc n cost account bank-conf ncb
            (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
        (privk "sig" c)) (pubk "enc" m))
    (enc
      (payreq c m b (hash cost n) (hash ncm item merc-conf) mtr
        (cat
          (sign
            (order c m b cost
              (enc n cost account bank-conf ncb
                (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
            (privk "sig" c))
          (enc n cost account bank-conf ncb
            (hash n (hash ncm item merc-conf)) (pubk "enc" b))))
      (pubk "enc" b)))
  (strand-map 0 1 2)
  (traces
    ((send
       (enc n cost item merc-conf ncm (hash n (hash ncb bank-conf))
         (sign
           (order c m b cost
             (enc n cost account bank-conf ncb
               (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
           (privk "sig" c)) (pubk "enc" m)))
      (recv
        (sign
          (bconf (hash c m b n cost (hash n (hash ncm item merc-conf)))
            btr mtr) (privk "sig" b)))
      (recv
        (sign
          (mconf (hash c m b n item cost (hash n (hash ncb bank-conf)))
            btr mtr) (privk "sig" m))))
    ((recv
       (enc
         (payreq c m b (hash cost n) (hash ncm item merc-conf) mtr
           (cat
             (sign
               (order c m b cost
                 (enc n cost account bank-conf ncb
                   (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
               (privk "sig" c))
             (enc n cost account bank-conf ncb
               (hash n (hash ncm item merc-conf)) (pubk "enc" b))))
         (pubk "enc" b)))
      (send
        (enc (hash ncb bank-conf)
          (sign
            (bconf
              (hash c m b n cost (hash n (hash ncm item merc-conf))) btr
              mtr) (privk "sig" b)) (pubk "enc" m))))
    ((recv
       (enc n cost item merc-conf ncm (hash n (hash ncb bank-conf))
         (sign
           (order c m b cost
             (enc n cost account bank-conf ncb
               (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
           (privk "sig" c)) (pubk "enc" m)))
      (send
        (enc
          (payreq c m b (hash cost n) (hash ncm item merc-conf) mtr
            (cat
              (sign
                (order c m b cost
                  (enc n cost account bank-conf ncb
                    (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
                (privk "sig" c))
              (enc n cost account bank-conf ncb
                (hash n (hash ncm item merc-conf)) (pubk "enc" b))))
          (pubk "enc" b)))))
  (label 4)
  (parent 3)
  (unrealized (0 1) (0 2))
  (maps
    ((0)
      ((account account) (cost cost) (n n) (ncb ncb) (ncm ncm)
        (item item) (merc-conf merc-conf) (bank-conf bank-conf)
        (btr btr) (mtr mtr) (c c) (m m) (b b))))
  (comment "1 in cohort - 1 not yet seen"))

(defskeleton minipay
  (vars (account acct) (cost amount) (n ncb ncm data) (item merchandise)
    (merc-conf bank-conf btr mtr text) (c m b name))
  (defstrand cust 3 (account account) (cost cost) (n n) (ncb ncb)
    (ncm ncm) (item item) (merc-conf merc-conf) (bank-conf bank-conf)
    (btr btr) (mtr mtr) (c c) (m m) (b b))
  (defstrand bank 2 (merc-conf-decommit (hash ncm item merc-conf))
    (account account) (cost cost) (n n) (ncb ncb) (bank-conf bank-conf)
    (btr btr) (mtr mtr) (c c) (m m) (b b))
  (defstrand merc 4
    (for-bank
      (enc n cost account bank-conf ncb
        (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
    (bank-conf-commit (hash n (hash ncb bank-conf)))
    (bank-conf-decommit (hash ncb bank-conf)) (cost cost) (n n)
    (ncm ncm) (item item) (merc-conf merc-conf) (btr btr) (mtr mtr)
    (c c) (m m) (b b))
  (precedes ((0 0) (2 0)) ((1 1) (2 2)) ((2 1) (1 0)) ((2 3) (0 1)))
  (non-orig (privk "enc" m) (privk "enc" b) (privk "sig" m)
    (privk "sig" b))
  (uniq-orig n btr mtr)
  (facts (neq n ncb) (neq n ncm) (neq ncm ncb))
  (goals
    (forall
      ((account acct) (cost amount) (n ncb ncm data) (item merchandise)
        (merc-conf bank-conf btr mtr text) (c m b name) (z strd))
      (implies
        (and (p "cust" z 3) (p "cust" "account" z account)
          (p "cust" "cost" z cost) (p "cust" "n" z n)
          (p "cust" "ncb" z ncb) (p "cust" "ncm" z ncm)
          (p "cust" "item" z item) (p "cust" "merc-conf" z merc-conf)
          (p "cust" "bank-conf" z bank-conf) (p "cust" "btr" z btr)
          (p "cust" "mtr" z mtr) (p "cust" "c" z c) (p "cust" "m" z m)
          (p "cust" "b" z b) (non (privk "enc" m)) (non (privk "enc" b))
          (non (privk "sig" m)) (non (privk "sig" b)) (uniq-at n z 0))
        (exists ((z-0 z-1 strd))
          (and (p "bank" z-0 2) (p "merc" z-1 5)
            (p "bank" "merc-conf-decommit" z-0
              (hash ncm item merc-conf))
            (p "bank" "account" z-0 account) (p "bank" "cost" z-0 cost)
            (p "bank" "n" z-0 n) (p "bank" "ncb" z-0 ncb)
            (p "bank" "bank-conf" z-0 bank-conf)
            (p "bank" "btr" z-0 btr) (p "bank" "mtr" z-0 mtr)
            (p "bank" "c" z-0 c) (p "bank" "m" z-0 m)
            (p "bank" "b" z-0 b)
            (p "merc" "for-bank" z-1
              (enc n cost account bank-conf ncb
                (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
            (p "merc" "bank-conf-commit" z-1
              (hash n (hash ncb bank-conf)))
            (p "merc" "bank-conf-decommit" z-1 (hash ncb bank-conf))
            (p "merc" "cost" z-1 cost) (p "merc" "n" z-1 n)
            (p "merc" "ncm" z-1 ncm) (p "merc" "item" z-1 item)
            (p "merc" "merc-conf" z-1 merc-conf)
            (p "merc" "btr" z-1 btr) (p "merc" "mtr" z-1 mtr)
            (p "merc" "c" z-1 c) (p "merc" "m" z-1 m)
            (p "merc" "b" z-1 b) (prec z 0 z-1 0) (prec z-0 1 z-1 2)
            (prec z-1 1 z-0 0) (prec z-1 3 z 1) (prec z-1 4 z 2)
            (uniq-at mtr z-1 1) (uniq-at btr z-0 1) (fact neq n ncb)
            (fact neq n ncm) (fact neq ncm ncb))))))
  (operation nonce-test (displaced 2 3 merc 4) btr (0 1)
    (enc (hash ncb bank-conf)
      (sign
        (bconf (hash c m b n cost (hash n (hash ncm item merc-conf)))
          btr mtr) (privk "sig" b)) (pubk "enc" m)))
  (strand-map 0 1 2)
  (traces
    ((send
       (enc n cost item merc-conf ncm (hash n (hash ncb bank-conf))
         (sign
           (order c m b cost
             (enc n cost account bank-conf ncb
               (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
           (privk "sig" c)) (pubk "enc" m)))
      (recv
        (sign
          (bconf (hash c m b n cost (hash n (hash ncm item merc-conf)))
            btr mtr) (privk "sig" b)))
      (recv
        (sign
          (mconf (hash c m b n item cost (hash n (hash ncb bank-conf)))
            btr mtr) (privk "sig" m))))
    ((recv
       (enc
         (payreq c m b (hash cost n) (hash ncm item merc-conf) mtr
           (cat
             (sign
               (order c m b cost
                 (enc n cost account bank-conf ncb
                   (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
               (privk "sig" c))
             (enc n cost account bank-conf ncb
               (hash n (hash ncm item merc-conf)) (pubk "enc" b))))
         (pubk "enc" b)))
      (send
        (enc (hash ncb bank-conf)
          (sign
            (bconf
              (hash c m b n cost (hash n (hash ncm item merc-conf))) btr
              mtr) (privk "sig" b)) (pubk "enc" m))))
    ((recv
       (enc n cost item merc-conf ncm (hash n (hash ncb bank-conf))
         (sign
           (order c m b cost
             (enc n cost account bank-conf ncb
               (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
           (privk "sig" c)) (pubk "enc" m)))
      (send
        (enc
          (payreq c m b (hash cost n) (hash ncm item merc-conf) mtr
            (cat
              (sign
                (order c m b cost
                  (enc n cost account bank-conf ncb
                    (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
                (privk "sig" c))
              (enc n cost account bank-conf ncb
                (hash n (hash ncm item merc-conf)) (pubk "enc" b))))
          (pubk "enc" b)))
      (recv
        (enc (hash ncb bank-conf)
          (sign
            (bconf
              (hash c m b n cost (hash n (hash ncm item merc-conf))) btr
              mtr) (privk "sig" b)) (pubk "enc" m)))
      (send
        (sign
          (bconf (hash c m b n cost (hash n (hash ncm item merc-conf)))
            btr mtr) (privk "sig" b)))))
  (label 5)
  (parent 4)
  (unrealized (0 2))
  (maps
    ((0)
      ((account account) (cost cost) (n n) (ncb ncb) (ncm ncm)
        (item item) (merc-conf merc-conf) (bank-conf bank-conf)
        (btr btr) (mtr mtr) (c c) (m m) (b b))))
  (comment "1 in cohort - 1 not yet seen"))

(defskeleton minipay
  (vars (account acct) (cost amount) (n ncb ncm data) (item merchandise)
    (bank-conf btr mtr merc-conf text) (c m b name))
  (defstrand cust 3 (account account) (cost cost) (n n) (ncb ncb)
    (ncm ncm) (item item) (merc-conf merc-conf) (bank-conf bank-conf)
    (btr btr) (mtr mtr) (c c) (m m) (b b))
  (defstrand bank 2 (merc-conf-decommit (hash ncm item merc-conf))
    (account account) (cost cost) (n n) (ncb ncb) (bank-conf bank-conf)
    (btr btr) (mtr mtr) (c c) (m m) (b b))
  (defstrand merc 5
    (for-bank
      (enc n cost account bank-conf ncb
        (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
    (bank-conf-commit (hash n (hash ncb bank-conf)))
    (bank-conf-decommit (hash ncb bank-conf)) (cost cost) (n n)
    (ncm ncm) (item item) (merc-conf merc-conf) (btr btr) (mtr mtr)
    (c c) (m m) (b b))
  (precedes ((0 0) (2 0)) ((1 1) (2 2)) ((2 1) (1 0)) ((2 3) (0 1))
    ((2 4) (0 2)))
  (non-orig (privk "enc" m) (privk "enc" b) (privk "sig" m)
    (privk "sig" b))
  (uniq-orig n btr mtr)
  (facts (neq n ncb) (neq n ncm) (neq ncm ncb))
  (goals
    (forall
      ((account acct) (cost amount) (n ncb ncm data) (item merchandise)
        (merc-conf bank-conf btr mtr text) (c m b name) (z strd))
      (implies
        (and (p "cust" z 3) (p "cust" "account" z account)
          (p "cust" "cost" z cost) (p "cust" "n" z n)
          (p "cust" "ncb" z ncb) (p "cust" "ncm" z ncm)
          (p "cust" "item" z item) (p "cust" "merc-conf" z merc-conf)
          (p "cust" "bank-conf" z bank-conf) (p "cust" "btr" z btr)
          (p "cust" "mtr" z mtr) (p "cust" "c" z c) (p "cust" "m" z m)
          (p "cust" "b" z b) (non (privk "enc" m)) (non (privk "enc" b))
          (non (privk "sig" m)) (non (privk "sig" b)) (uniq-at n z 0))
        (exists ((z-0 z-1 strd))
          (and (p "bank" z-0 2) (p "merc" z-1 5)
            (p "bank" "merc-conf-decommit" z-0
              (hash ncm item merc-conf))
            (p "bank" "account" z-0 account) (p "bank" "cost" z-0 cost)
            (p "bank" "n" z-0 n) (p "bank" "ncb" z-0 ncb)
            (p "bank" "bank-conf" z-0 bank-conf)
            (p "bank" "btr" z-0 btr) (p "bank" "mtr" z-0 mtr)
            (p "bank" "c" z-0 c) (p "bank" "m" z-0 m)
            (p "bank" "b" z-0 b)
            (p "merc" "for-bank" z-1
              (enc n cost account bank-conf ncb
                (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
            (p "merc" "bank-conf-commit" z-1
              (hash n (hash ncb bank-conf)))
            (p "merc" "bank-conf-decommit" z-1 (hash ncb bank-conf))
            (p "merc" "cost" z-1 cost) (p "merc" "n" z-1 n)
            (p "merc" "ncm" z-1 ncm) (p "merc" "item" z-1 item)
            (p "merc" "merc-conf" z-1 merc-conf)
            (p "merc" "btr" z-1 btr) (p "merc" "mtr" z-1 mtr)
            (p "merc" "c" z-1 c) (p "merc" "m" z-1 m)
            (p "merc" "b" z-1 b) (prec z 0 z-1 0) (prec z-0 1 z-1 2)
            (prec z-1 1 z-0 0) (prec z-1 3 z 1) (prec z-1 4 z 2)
            (uniq-at mtr z-1 1) (uniq-at btr z-0 1) (fact neq n ncb)
            (fact neq n ncm) (fact neq ncm ncb))))))
  (operation encryption-test (displaced 2 3 merc 5)
    (sign
      (mconf (hash c m b n item cost (hash n (hash ncb bank-conf))) btr
        mtr) (privk "sig" m)) (0 2))
  (strand-map 0 1 2)
  (traces
    ((send
       (enc n cost item merc-conf ncm (hash n (hash ncb bank-conf))
         (sign
           (order c m b cost
             (enc n cost account bank-conf ncb
               (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
           (privk "sig" c)) (pubk "enc" m)))
      (recv
        (sign
          (bconf (hash c m b n cost (hash n (hash ncm item merc-conf)))
            btr mtr) (privk "sig" b)))
      (recv
        (sign
          (mconf (hash c m b n item cost (hash n (hash ncb bank-conf)))
            btr mtr) (privk "sig" m))))
    ((recv
       (enc
         (payreq c m b (hash cost n) (hash ncm item merc-conf) mtr
           (cat
             (sign
               (order c m b cost
                 (enc n cost account bank-conf ncb
                   (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
               (privk "sig" c))
             (enc n cost account bank-conf ncb
               (hash n (hash ncm item merc-conf)) (pubk "enc" b))))
         (pubk "enc" b)))
      (send
        (enc (hash ncb bank-conf)
          (sign
            (bconf
              (hash c m b n cost (hash n (hash ncm item merc-conf))) btr
              mtr) (privk "sig" b)) (pubk "enc" m))))
    ((recv
       (enc n cost item merc-conf ncm (hash n (hash ncb bank-conf))
         (sign
           (order c m b cost
             (enc n cost account bank-conf ncb
               (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
           (privk "sig" c)) (pubk "enc" m)))
      (send
        (enc
          (payreq c m b (hash cost n) (hash ncm item merc-conf) mtr
            (cat
              (sign
                (order c m b cost
                  (enc n cost account bank-conf ncb
                    (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
                (privk "sig" c))
              (enc n cost account bank-conf ncb
                (hash n (hash ncm item merc-conf)) (pubk "enc" b))))
          (pubk "enc" b)))
      (recv
        (enc (hash ncb bank-conf)
          (sign
            (bconf
              (hash c m b n cost (hash n (hash ncm item merc-conf))) btr
              mtr) (privk "sig" b)) (pubk "enc" m)))
      (send
        (sign
          (bconf (hash c m b n cost (hash n (hash ncm item merc-conf)))
            btr mtr) (privk "sig" b)))
      (send
        (sign
          (mconf (hash c m b n item cost (hash n (hash ncb bank-conf)))
            btr mtr) (privk "sig" m)))))
  (label 6)
  (parent 5)
  (realized)
  (shape)
  (satisfies yes)
  (maps
    ((0)
      ((account account) (cost cost) (n n) (ncb ncb) (ncm ncm)
        (item item) (merc-conf merc-conf) (bank-conf bank-conf)
        (btr btr) (mtr mtr) (c c) (m m) (b b))))
  (origs (mtr (2 1)) (btr (1 1)) (n (0 0))))

(comment "Nothing left to do")

(defprotocol minipay basic
  (defrole cust
    (vars (c m b name) (cost amount) (item merchandise)
      (merc-conf bank-conf btr mtr text) (account acct)
      (n ncb ncm data))
    (trace
      (send
        (enc n cost item merc-conf ncm (hash n (hash ncb bank-conf))
          (sign
            (order c m b cost
              (enc n cost account bank-conf ncb
                (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
            (privk "sig" c)) (pubk "enc" m)))
      (recv
        (sign
          (bconf (hash c m b n cost (hash n (hash ncm item merc-conf)))
            btr mtr) (privk "sig" b)))
      (recv
        (sign
          (mconf (hash c m b n item cost (hash n (hash ncb bank-conf)))
            btr mtr) (privk "sig" m))))
    (facts (neq n ncb) (neq n ncm) (neq ncm ncb)))
  (defrole merc
    (vars (c m b name) (cost amount) (item merchandise)
      (merc-conf btr mtr text) (n ncm data)
      (for-bank bank-conf-commit bank-conf-decommit mesg))
    (trace
      (recv
        (enc n cost item merc-conf ncm bank-conf-commit
          (sign (order c m b cost for-bank) (privk "sig" c))
          (pubk "enc" m)))
      (send
        (enc
          (payreq c m b (hash cost n) (hash ncm item merc-conf) mtr
            (cat (sign (order c m b cost for-bank) (privk "sig" c))
              for-bank)) (pubk "enc" b)))
      (recv
        (enc bank-conf-decommit
          (sign
            (bconf
              (hash c m b n cost (hash n (hash ncm item merc-conf))) btr
              mtr) (privk "sig" b)) (pubk "enc" m)))
      (send
        (sign
          (bconf (hash c m b n cost (hash n (hash ncm item merc-conf)))
            btr mtr) (privk "sig" b)))
      (send
        (sign
          (mconf (hash c m b n item cost (hash n bank-conf-decommit))
            btr mtr) (privk "sig" m))))
    (uniq-orig mtr))
  (defrole bank
    (vars (c m b name) (cost amount) (bank-conf btr mtr text)
      (merc-conf-decommit mesg) (account acct) (n ncb data))
    (trace
      (recv
        (enc
          (payreq c m b (hash cost n) merc-conf-decommit mtr
            (cat
              (sign
                (order c m b cost
                  (enc n cost account bank-conf ncb
                    (hash n merc-conf-decommit) (pubk "enc" b)))
                (privk "sig" c))
              (enc n cost account bank-conf ncb
                (hash n merc-conf-decommit) (pubk "enc" b))))
          (pubk "enc" b)))
      (send
        (enc (hash ncb bank-conf)
          (sign
            (bconf (hash c m b n cost (hash n merc-conf-decommit)) btr
              mtr) (privk "sig" b)) (pubk "enc" m))))
    (uniq-orig btr))
  (defrule cheq-merc-4
    (forall
      ((z strd) (n data) (bank-conf-decommit bank-conf-commit mesg))
      (implies
        (and (p "merc" z (idx 4)) (p "merc" "n" z n)
          (p "merc" "bank-conf-decommit" z bank-conf-decommit)
          (p "merc" "bank-conf-commit" z bank-conf-commit))
        (= bank-conf-commit (hash n bank-conf-decommit)))))
  (defgenrule neqRl_indx
    (forall ((x indx)) (implies (fact neq x x) (false))))
  (defgenrule neqRl_strd
    (forall ((x strd)) (implies (fact neq x x) (false))))
  (defgenrule neqRl_mesg
    (forall ((x mesg)) (implies (fact neq x x) (false))))
  (defgenrule fact-cust-neq2
    (forall ((z strd) (ncb n data))
      (implies
        (and (p "cust" z (idx 1)) (p "cust" "n" z n)
          (p "cust" "ncb" z ncb)) (fact neq n ncb))))
  (defgenrule fact-cust-neq1
    (forall ((z strd) (ncm n data))
      (implies
        (and (p "cust" z (idx 1)) (p "cust" "n" z n)
          (p "cust" "ncm" z ncm)) (fact neq n ncm))))
  (defgenrule fact-cust-neq0
    (forall ((z strd) (ncb ncm data))
      (implies
        (and (p "cust" z (idx 1)) (p "cust" "ncm" z ncm)
          (p "cust" "ncb" z ncb)) (fact neq ncm ncb))))
  (defgenrule neqRl_indx
    (forall ((x indx)) (implies (fact neq x x) (false))))
  (defgenrule neqRl_strd
    (forall ((x strd)) (implies (fact neq x x) (false))))
  (defgenrule neqRl_mesg
    (forall ((x mesg)) (implies (fact neq x x) (false))))
  (defgenrule fact-cust-neq2
    (forall ((z strd) (ncb n data))
      (implies
        (and (p "cust" z (idx 1)) (p "cust" "n" z n)
          (p "cust" "ncb" z ncb)) (fact neq n ncb))))
  (defgenrule fact-cust-neq1
    (forall ((z strd) (ncm n data))
      (implies
        (and (p "cust" z (idx 1)) (p "cust" "n" z n)
          (p "cust" "ncm" z ncm)) (fact neq n ncm))))
  (defgenrule fact-cust-neq0
    (forall ((z strd) (ncb ncm data))
      (implies
        (and (p "cust" z (idx 1)) (p "cust" "ncm" z ncm)
          (p "cust" "ncb" z ncb)) (fact neq ncm ncb))))
  (lang (acct atom) (amount atom) (merchandise atom) (sign sign)
    (order (tuple 5)) (bconf (tuple 3)) (mconf (tuple 3))
    (payreq (tuple 7))))

(defskeleton minipay
  (vars (for-bank bank-conf-commit bank-conf-decommit mesg)
    (cost amount) (n ncm data) (item merchandise)
    (merc-conf btr mtr text) (c m b name))
  (defstrand merc 3 (for-bank for-bank)
    (bank-conf-commit bank-conf-commit)
    (bank-conf-decommit bank-conf-decommit) (cost cost) (n n) (ncm ncm)
    (item item) (merc-conf merc-conf) (btr btr) (mtr mtr) (c c) (m m)
    (b b))
  (non-orig (privk "enc" m) (privk "enc" b) (privk "sig" m)
    (privk "sig" b))
  (uniq-orig mtr)
  (goals
    (forall
      ((for-bank bank-conf-commit bank-conf-decommit mesg) (cost amount)
        (n ncm data) (item merchandise) (merc-conf btr mtr text)
        (c m b name) (z strd))
      (implies
        (and (p "merc" z 3) (p "merc" "for-bank" z for-bank)
          (p "merc" "bank-conf-commit" z bank-conf-commit)
          (p "merc" "bank-conf-decommit" z bank-conf-decommit)
          (p "merc" "cost" z cost) (p "merc" "n" z n)
          (p "merc" "ncm" z ncm) (p "merc" "item" z item)
          (p "merc" "merc-conf" z merc-conf) (p "merc" "btr" z btr)
          (p "merc" "mtr" z mtr) (p "merc" "c" z c) (p "merc" "m" z m)
          (p "merc" "b" z b) (non (privk "enc" m)) (non (privk "enc" b))
          (non (privk "sig" m)) (non (privk "sig" b)) (uniq-at mtr z 1))
        (exists ((account acct) (ncb data) (bank-conf text) (z-0 strd))
          (and
            (= for-bank
              (enc n cost account bank-conf ncb
                (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
            (= bank-conf-decommit (hash ncb bank-conf)) (p "bank" z-0 2)
            (p "merc" "for-bank" z
              (enc n cost account bank-conf ncb
                (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
            (p "merc" "bank-conf-decommit" z (hash ncb bank-conf))
            (p "bank" "merc-conf-decommit" z-0
              (hash ncm item merc-conf))
            (p "bank" "account" z-0 account) (p "bank" "cost" z-0 cost)
            (p "bank" "n" z-0 n) (p "bank" "ncb" z-0 ncb)
            (p "bank" "bank-conf" z-0 bank-conf)
            (p "bank" "btr" z-0 btr) (p "bank" "mtr" z-0 mtr)
            (p "bank" "c" z-0 c) (p "bank" "m" z-0 m)
            (p "bank" "b" z-0 b) (prec z 1 z-0 0) (prec z-0 1 z 2)
            (uniq-at btr z-0 1))))))
  (traces
    ((recv
       (enc n cost item merc-conf ncm bank-conf-commit
         (sign (order c m b cost for-bank) (privk "sig" c))
         (pubk "enc" m)))
      (send
        (enc
          (payreq c m b (hash cost n) (hash ncm item merc-conf) mtr
            (cat (sign (order c m b cost for-bank) (privk "sig" c))
              for-bank)) (pubk "enc" b)))
      (recv
        (enc bank-conf-decommit
          (sign
            (bconf
              (hash c m b n cost (hash n (hash ncm item merc-conf))) btr
              mtr) (privk "sig" b)) (pubk "enc" m)))))
  (label 7)
  (unrealized (0 2))
  (maps
    ((0)
      ((for-bank for-bank) (bank-conf-commit bank-conf-commit)
        (bank-conf-decommit bank-conf-decommit) (cost cost) (n n)
        (ncm ncm) (item item) (merc-conf merc-conf) (btr btr) (mtr mtr)
        (c c) (m m) (b b))))
  (origs (mtr (0 1)))
  (comment "1 in cohort - 1 not yet seen"))

(defskeleton minipay
  (vars (bank-conf-commit bank-conf-decommit mesg) (account acct)
    (cost amount) (n ncm ncb data) (item merchandise)
    (merc-conf btr mtr bank-conf btr-0 text) (c m b name))
  (defstrand merc 3
    (for-bank
      (enc n cost account bank-conf ncb
        (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
    (bank-conf-commit bank-conf-commit)
    (bank-conf-decommit bank-conf-decommit) (cost cost) (n n) (ncm ncm)
    (item item) (merc-conf merc-conf) (btr btr) (mtr mtr) (c c) (m m)
    (b b))
  (defstrand bank 2 (merc-conf-decommit (hash ncm item merc-conf))
    (account account) (cost cost) (n n) (ncb ncb) (bank-conf bank-conf)
    (btr btr-0) (mtr mtr) (c c) (m m) (b b))
  (precedes ((0 1) (1 0)) ((1 1) (0 2)))
  (non-orig (privk "enc" m) (privk "enc" b) (privk "sig" m)
    (privk "sig" b))
  (uniq-orig mtr btr-0)
  (goals
    (forall
      ((for-bank bank-conf-commit bank-conf-decommit mesg) (cost amount)
        (n ncm data) (item merchandise) (merc-conf btr mtr text)
        (c m b name) (z strd))
      (implies
        (and (p "merc" z 3) (p "merc" "for-bank" z for-bank)
          (p "merc" "bank-conf-commit" z bank-conf-commit)
          (p "merc" "bank-conf-decommit" z bank-conf-decommit)
          (p "merc" "cost" z cost) (p "merc" "n" z n)
          (p "merc" "ncm" z ncm) (p "merc" "item" z item)
          (p "merc" "merc-conf" z merc-conf) (p "merc" "btr" z btr)
          (p "merc" "mtr" z mtr) (p "merc" "c" z c) (p "merc" "m" z m)
          (p "merc" "b" z b) (non (privk "enc" m)) (non (privk "enc" b))
          (non (privk "sig" m)) (non (privk "sig" b)) (uniq-at mtr z 1))
        (exists ((account acct) (ncb data) (bank-conf text) (z-0 strd))
          (and
            (= for-bank
              (enc n cost account bank-conf ncb
                (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
            (= bank-conf-decommit (hash ncb bank-conf)) (p "bank" z-0 2)
            (p "merc" "for-bank" z
              (enc n cost account bank-conf ncb
                (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
            (p "merc" "bank-conf-decommit" z (hash ncb bank-conf))
            (p "bank" "merc-conf-decommit" z-0
              (hash ncm item merc-conf))
            (p "bank" "account" z-0 account) (p "bank" "cost" z-0 cost)
            (p "bank" "n" z-0 n) (p "bank" "ncb" z-0 ncb)
            (p "bank" "bank-conf" z-0 bank-conf)
            (p "bank" "btr" z-0 btr) (p "bank" "mtr" z-0 mtr)
            (p "bank" "c" z-0 c) (p "bank" "m" z-0 m)
            (p "bank" "b" z-0 b) (prec z 1 z-0 0) (prec z-0 1 z 2)
            (uniq-at btr z-0 1))))))
  (operation nonce-test (added-strand bank 2) mtr (0 2)
    (enc
      (payreq c m b (hash cost n) (hash ncm item merc-conf) mtr
        (cat
          (sign
            (order c m b cost
              (enc n cost account bank-conf ncb
                (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
            (privk "sig" c))
          (enc n cost account bank-conf ncb
            (hash n (hash ncm item merc-conf)) (pubk "enc" b))))
      (pubk "enc" b)))
  (strand-map 0)
  (traces
    ((recv
       (enc n cost item merc-conf ncm bank-conf-commit
         (sign
           (order c m b cost
             (enc n cost account bank-conf ncb
               (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
           (privk "sig" c)) (pubk "enc" m)))
      (send
        (enc
          (payreq c m b (hash cost n) (hash ncm item merc-conf) mtr
            (cat
              (sign
                (order c m b cost
                  (enc n cost account bank-conf ncb
                    (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
                (privk "sig" c))
              (enc n cost account bank-conf ncb
                (hash n (hash ncm item merc-conf)) (pubk "enc" b))))
          (pubk "enc" b)))
      (recv
        (enc bank-conf-decommit
          (sign
            (bconf
              (hash c m b n cost (hash n (hash ncm item merc-conf))) btr
              mtr) (privk "sig" b)) (pubk "enc" m))))
    ((recv
       (enc
         (payreq c m b (hash cost n) (hash ncm item merc-conf) mtr
           (cat
             (sign
               (order c m b cost
                 (enc n cost account bank-conf ncb
                   (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
               (privk "sig" c))
             (enc n cost account bank-conf ncb
               (hash n (hash ncm item merc-conf)) (pubk "enc" b))))
         (pubk "enc" b)))
      (send
        (enc (hash ncb bank-conf)
          (sign
            (bconf
              (hash c m b n cost (hash n (hash ncm item merc-conf)))
              btr-0 mtr) (privk "sig" b)) (pubk "enc" m)))))
  (label 8)
  (parent 7)
  (unrealized (0 2))
  (maps
    ((0)
      ((for-bank
         (enc n cost account bank-conf ncb
           (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
        (bank-conf-commit bank-conf-commit)
        (bank-conf-decommit bank-conf-decommit) (cost cost) (n n)
        (ncm ncm) (item item) (merc-conf merc-conf) (btr btr) (mtr mtr)
        (c c) (m m) (b b))))
  (comment "1 in cohort - 1 not yet seen"))

(defskeleton minipay
  (vars (bank-conf-commit mesg) (account acct) (cost amount)
    (n ncm ncb data) (item merchandise)
    (merc-conf mtr bank-conf btr text) (c m b name))
  (defstrand merc 3
    (for-bank
      (enc n cost account bank-conf ncb
        (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
    (bank-conf-commit bank-conf-commit)
    (bank-conf-decommit (hash ncb bank-conf)) (cost cost) (n n)
    (ncm ncm) (item item) (merc-conf merc-conf) (btr btr) (mtr mtr)
    (c c) (m m) (b b))
  (defstrand bank 2 (merc-conf-decommit (hash ncm item merc-conf))
    (account account) (cost cost) (n n) (ncb ncb) (bank-conf bank-conf)
    (btr btr) (mtr mtr) (c c) (m m) (b b))
  (precedes ((0 1) (1 0)) ((1 1) (0 2)))
  (non-orig (privk "enc" m) (privk "enc" b) (privk "sig" m)
    (privk "sig" b))
  (uniq-orig mtr btr)
  (goals
    (forall
      ((for-bank bank-conf-commit bank-conf-decommit mesg) (cost amount)
        (n ncm data) (item merchandise) (merc-conf btr mtr text)
        (c m b name) (z strd))
      (implies
        (and (p "merc" z 3) (p "merc" "for-bank" z for-bank)
          (p "merc" "bank-conf-commit" z bank-conf-commit)
          (p "merc" "bank-conf-decommit" z bank-conf-decommit)
          (p "merc" "cost" z cost) (p "merc" "n" z n)
          (p "merc" "ncm" z ncm) (p "merc" "item" z item)
          (p "merc" "merc-conf" z merc-conf) (p "merc" "btr" z btr)
          (p "merc" "mtr" z mtr) (p "merc" "c" z c) (p "merc" "m" z m)
          (p "merc" "b" z b) (non (privk "enc" m)) (non (privk "enc" b))
          (non (privk "sig" m)) (non (privk "sig" b)) (uniq-at mtr z 1))
        (exists ((account acct) (ncb data) (bank-conf text) (z-0 strd))
          (and
            (= for-bank
              (enc n cost account bank-conf ncb
                (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
            (= bank-conf-decommit (hash ncb bank-conf)) (p "bank" z-0 2)
            (p "merc" "for-bank" z
              (enc n cost account bank-conf ncb
                (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
            (p "merc" "bank-conf-decommit" z (hash ncb bank-conf))
            (p "bank" "merc-conf-decommit" z-0
              (hash ncm item merc-conf))
            (p "bank" "account" z-0 account) (p "bank" "cost" z-0 cost)
            (p "bank" "n" z-0 n) (p "bank" "ncb" z-0 ncb)
            (p "bank" "bank-conf" z-0 bank-conf)
            (p "bank" "btr" z-0 btr) (p "bank" "mtr" z-0 mtr)
            (p "bank" "c" z-0 c) (p "bank" "m" z-0 m)
            (p "bank" "b" z-0 b) (prec z 1 z-0 0) (prec z-0 1 z 2)
            (uniq-at btr z-0 1))))))
  (operation nonce-test
    (contracted (bank-conf-decommit (hash ncb bank-conf)) (btr-0 btr))
    mtr (0 2)
    (enc (hash ncb bank-conf)
      (sign
        (bconf (hash c m b n cost (hash n (hash ncm item merc-conf)))
          btr mtr) (privk "sig" b)) (pubk "enc" m))
    (enc
      (payreq c m b (hash cost n) (hash ncm item merc-conf) mtr
        (cat
          (sign
            (order c m b cost
              (enc n cost account bank-conf ncb
                (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
            (privk "sig" c))
          (enc n cost account bank-conf ncb
            (hash n (hash ncm item merc-conf)) (pubk "enc" b))))
      (pubk "enc" b)))
  (strand-map 0 1)
  (traces
    ((recv
       (enc n cost item merc-conf ncm bank-conf-commit
         (sign
           (order c m b cost
             (enc n cost account bank-conf ncb
               (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
           (privk "sig" c)) (pubk "enc" m)))
      (send
        (enc
          (payreq c m b (hash cost n) (hash ncm item merc-conf) mtr
            (cat
              (sign
                (order c m b cost
                  (enc n cost account bank-conf ncb
                    (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
                (privk "sig" c))
              (enc n cost account bank-conf ncb
                (hash n (hash ncm item merc-conf)) (pubk "enc" b))))
          (pubk "enc" b)))
      (recv
        (enc (hash ncb bank-conf)
          (sign
            (bconf
              (hash c m b n cost (hash n (hash ncm item merc-conf))) btr
              mtr) (privk "sig" b)) (pubk "enc" m))))
    ((recv
       (enc
         (payreq c m b (hash cost n) (hash ncm item merc-conf) mtr
           (cat
             (sign
               (order c m b cost
                 (enc n cost account bank-conf ncb
                   (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
               (privk "sig" c))
             (enc n cost account bank-conf ncb
               (hash n (hash ncm item merc-conf)) (pubk "enc" b))))
         (pubk "enc" b)))
      (send
        (enc (hash ncb bank-conf)
          (sign
            (bconf
              (hash c m b n cost (hash n (hash ncm item merc-conf))) btr
              mtr) (privk "sig" b)) (pubk "enc" m)))))
  (label 9)
  (parent 8)
  (realized)
  (shape)
  (satisfies yes)
  (maps
    ((0)
      ((for-bank
         (enc n cost account bank-conf ncb
           (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
        (bank-conf-commit bank-conf-commit)
        (bank-conf-decommit (hash ncb bank-conf)) (cost cost) (n n)
        (ncm ncm) (item item) (merc-conf merc-conf) (btr btr) (mtr mtr)
        (c c) (m m) (b b))))
  (origs (btr (1 1)) (mtr (0 1))))

(comment "Nothing left to do")

(defprotocol minipay basic
  (defrole cust
    (vars (c m b name) (cost amount) (item merchandise)
      (merc-conf bank-conf btr mtr text) (account acct)
      (n ncb ncm data))
    (trace
      (send
        (enc n cost item merc-conf ncm (hash n (hash ncb bank-conf))
          (sign
            (order c m b cost
              (enc n cost account bank-conf ncb
                (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
            (privk "sig" c)) (pubk "enc" m)))
      (recv
        (sign
          (bconf (hash c m b n cost (hash n (hash ncm item merc-conf)))
            btr mtr) (privk "sig" b)))
      (recv
        (sign
          (mconf (hash c m b n item cost (hash n (hash ncb bank-conf)))
            btr mtr) (privk "sig" m))))
    (facts (neq n ncb) (neq n ncm) (neq ncm ncb)))
  (defrole merc
    (vars (c m b name) (cost amount) (item merchandise)
      (merc-conf btr mtr text) (n ncm data)
      (for-bank bank-conf-commit bank-conf-decommit mesg))
    (trace
      (recv
        (enc n cost item merc-conf ncm bank-conf-commit
          (sign (order c m b cost for-bank) (privk "sig" c))
          (pubk "enc" m)))
      (send
        (enc
          (payreq c m b (hash cost n) (hash ncm item merc-conf) mtr
            (cat (sign (order c m b cost for-bank) (privk "sig" c))
              for-bank)) (pubk "enc" b)))
      (recv
        (enc bank-conf-decommit
          (sign
            (bconf
              (hash c m b n cost (hash n (hash ncm item merc-conf))) btr
              mtr) (privk "sig" b)) (pubk "enc" m)))
      (send
        (sign
          (bconf (hash c m b n cost (hash n (hash ncm item merc-conf)))
            btr mtr) (privk "sig" b)))
      (send
        (sign
          (mconf (hash c m b n item cost (hash n bank-conf-decommit))
            btr mtr) (privk "sig" m))))
    (uniq-orig mtr))
  (defrole bank
    (vars (c m b name) (cost amount) (bank-conf btr mtr text)
      (merc-conf-decommit mesg) (account acct) (n ncb data))
    (trace
      (recv
        (enc
          (payreq c m b (hash cost n) merc-conf-decommit mtr
            (cat
              (sign
                (order c m b cost
                  (enc n cost account bank-conf ncb
                    (hash n merc-conf-decommit) (pubk "enc" b)))
                (privk "sig" c))
              (enc n cost account bank-conf ncb
                (hash n merc-conf-decommit) (pubk "enc" b))))
          (pubk "enc" b)))
      (send
        (enc (hash ncb bank-conf)
          (sign
            (bconf (hash c m b n cost (hash n merc-conf-decommit)) btr
              mtr) (privk "sig" b)) (pubk "enc" m))))
    (uniq-orig btr))
  (defrule cheq-merc-4
    (forall
      ((z strd) (n data) (bank-conf-decommit bank-conf-commit mesg))
      (implies
        (and (p "merc" z (idx 4)) (p "merc" "n" z n)
          (p "merc" "bank-conf-decommit" z bank-conf-decommit)
          (p "merc" "bank-conf-commit" z bank-conf-commit))
        (= bank-conf-commit (hash n bank-conf-decommit)))))
  (defgenrule neqRl_indx
    (forall ((x indx)) (implies (fact neq x x) (false))))
  (defgenrule neqRl_strd
    (forall ((x strd)) (implies (fact neq x x) (false))))
  (defgenrule neqRl_mesg
    (forall ((x mesg)) (implies (fact neq x x) (false))))
  (defgenrule fact-cust-neq2
    (forall ((z strd) (ncb n data))
      (implies
        (and (p "cust" z (idx 1)) (p "cust" "n" z n)
          (p "cust" "ncb" z ncb)) (fact neq n ncb))))
  (defgenrule fact-cust-neq1
    (forall ((z strd) (ncm n data))
      (implies
        (and (p "cust" z (idx 1)) (p "cust" "n" z n)
          (p "cust" "ncm" z ncm)) (fact neq n ncm))))
  (defgenrule fact-cust-neq0
    (forall ((z strd) (ncb ncm data))
      (implies
        (and (p "cust" z (idx 1)) (p "cust" "ncm" z ncm)
          (p "cust" "ncb" z ncb)) (fact neq ncm ncb))))
  (defgenrule neqRl_indx
    (forall ((x indx)) (implies (fact neq x x) (false))))
  (defgenrule neqRl_strd
    (forall ((x strd)) (implies (fact neq x x) (false))))
  (defgenrule neqRl_mesg
    (forall ((x mesg)) (implies (fact neq x x) (false))))
  (defgenrule fact-cust-neq2
    (forall ((z strd) (ncb n data))
      (implies
        (and (p "cust" z (idx 1)) (p "cust" "n" z n)
          (p "cust" "ncb" z ncb)) (fact neq n ncb))))
  (defgenrule fact-cust-neq1
    (forall ((z strd) (ncm n data))
      (implies
        (and (p "cust" z (idx 1)) (p "cust" "n" z n)
          (p "cust" "ncm" z ncm)) (fact neq n ncm))))
  (defgenrule fact-cust-neq0
    (forall ((z strd) (ncb ncm data))
      (implies
        (and (p "cust" z (idx 1)) (p "cust" "ncm" z ncm)
          (p "cust" "ncb" z ncb)) (fact neq ncm ncb))))
  (lang (acct atom) (amount atom) (merchandise atom) (sign sign)
    (order (tuple 5)) (bconf (tuple 3)) (mconf (tuple 3))
    (payreq (tuple 7))))

(defskeleton minipay
  (vars (merc-conf-decommit mesg) (account acct) (cost amount)
    (n ncb data) (bank-conf btr mtr text) (c m b name))
  (defstrand bank 2 (merc-conf-decommit merc-conf-decommit)
    (account account) (cost cost) (n n) (ncb ncb) (bank-conf bank-conf)
    (btr btr) (mtr mtr) (c c) (m m) (b b))
  (non-orig (privk "enc" m) (privk "enc" b) (privk "sig" c)
    (privk "sig" m))
  (uniq-orig btr)
  (goals
    (forall
      ((merc-conf-decommit mesg) (account acct) (cost amount)
        (n ncb data) (bank-conf btr mtr text) (c m b name) (z strd))
      (implies
        (and (p "bank" z 2)
          (p "bank" "merc-conf-decommit" z merc-conf-decommit)
          (p "bank" "account" z account) (p "bank" "cost" z cost)
          (p "bank" "n" z n) (p "bank" "ncb" z ncb)
          (p "bank" "bank-conf" z bank-conf) (p "bank" "btr" z btr)
          (p "bank" "mtr" z mtr) (p "bank" "c" z c) (p "bank" "m" z m)
          (p "bank" "b" z b) (non (privk "enc" m)) (non (privk "enc" b))
          (non (privk "sig" c)) (non (privk "sig" m)) (uniq-at btr z 1))
        (exists
          ((ncm data) (item merchandise) (merc-conf text)
            (z-0 z-1 strd))
          (and (= merc-conf-decommit (hash ncm item merc-conf))
            (p "cust" z-0 1) (p "merc" z-1 2)
            (p "bank" "merc-conf-decommit" z (hash ncm item merc-conf))
            (p "cust" "account" z-0 account) (p "cust" "cost" z-0 cost)
            (p "cust" "n" z-0 n) (p "cust" "ncb" z-0 ncb)
            (p "cust" "ncm" z-0 ncm) (p "cust" "item" z-0 item)
            (p "cust" "merc-conf" z-0 merc-conf)
            (p "cust" "bank-conf" z-0 bank-conf) (p "cust" "c" z-0 c)
            (p "cust" "m" z-0 m) (p "cust" "b" z-0 b)
            (p "merc" "for-bank" z-1
              (enc n cost account bank-conf ncb
                (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
            (p "merc" "bank-conf-commit" z-1
              (hash n (hash ncb bank-conf))) (p "merc" "cost" z-1 cost)
            (p "merc" "n" z-1 n) (p "merc" "ncm" z-1 ncm)
            (p "merc" "item" z-1 item)
            (p "merc" "merc-conf" z-1 merc-conf)
            (p "merc" "mtr" z-1 mtr) (p "merc" "c" z-1 c)
            (p "merc" "m" z-1 m) (p "merc" "b" z-1 b) (prec z-0 0 z-1 0)
            (prec z-1 1 z 0) (uniq-at mtr z-1 1) (fact neq n ncb)
            (fact neq n ncm) (fact neq ncm ncb))))))
  (traces
    ((recv
       (enc
         (payreq c m b (hash cost n) merc-conf-decommit mtr
           (cat
             (sign
               (order c m b cost
                 (enc n cost account bank-conf ncb
                   (hash n merc-conf-decommit) (pubk "enc" b)))
               (privk "sig" c))
             (enc n cost account bank-conf ncb
               (hash n merc-conf-decommit) (pubk "enc" b))))
         (pubk "enc" b)))
      (send
        (enc (hash ncb bank-conf)
          (sign
            (bconf (hash c m b n cost (hash n merc-conf-decommit)) btr
              mtr) (privk "sig" b)) (pubk "enc" m)))))
  (label 10)
  (unrealized (0 0))
  (maps
    ((0)
      ((merc-conf-decommit merc-conf-decommit) (account account)
        (cost cost) (n n) (ncb ncb) (bank-conf bank-conf) (btr btr)
        (mtr mtr) (c c) (m m) (b b))))
  (origs (btr (0 1)))
  (comment "1 in cohort - 1 not yet seen"))

(defskeleton minipay
  (vars (account acct) (cost amount) (n ncb ncm data) (item merchandise)
    (bank-conf btr mtr merc-conf text) (c m b name))
  (defstrand bank 2 (merc-conf-decommit (hash ncm item merc-conf))
    (account account) (cost cost) (n n) (ncb ncb) (bank-conf bank-conf)
    (btr btr) (mtr mtr) (c c) (m m) (b b))
  (defstrand cust 1 (account account) (cost cost) (n n) (ncb ncb)
    (ncm ncm) (item item) (merc-conf merc-conf) (bank-conf bank-conf)
    (c c) (m m) (b b))
  (precedes ((1 0) (0 0)))
  (non-orig (privk "enc" m) (privk "enc" b) (privk "sig" c)
    (privk "sig" m))
  (uniq-orig btr)
  (facts (neq n ncb) (neq n ncm) (neq ncm ncb))
  (goals
    (forall
      ((merc-conf-decommit mesg) (account acct) (cost amount)
        (n ncb data) (bank-conf btr mtr text) (c m b name) (z strd))
      (implies
        (and (p "bank" z 2)
          (p "bank" "merc-conf-decommit" z merc-conf-decommit)
          (p "bank" "account" z account) (p "bank" "cost" z cost)
          (p "bank" "n" z n) (p "bank" "ncb" z ncb)
          (p "bank" "bank-conf" z bank-conf) (p "bank" "btr" z btr)
          (p "bank" "mtr" z mtr) (p "bank" "c" z c) (p "bank" "m" z m)
          (p "bank" "b" z b) (non (privk "enc" m)) (non (privk "enc" b))
          (non (privk "sig" c)) (non (privk "sig" m)) (uniq-at btr z 1))
        (exists
          ((ncm data) (item merchandise) (merc-conf text)
            (z-0 z-1 strd))
          (and (= merc-conf-decommit (hash ncm item merc-conf))
            (p "cust" z-0 1) (p "merc" z-1 2)
            (p "bank" "merc-conf-decommit" z (hash ncm item merc-conf))
            (p "cust" "account" z-0 account) (p "cust" "cost" z-0 cost)
            (p "cust" "n" z-0 n) (p "cust" "ncb" z-0 ncb)
            (p "cust" "ncm" z-0 ncm) (p "cust" "item" z-0 item)
            (p "cust" "merc-conf" z-0 merc-conf)
            (p "cust" "bank-conf" z-0 bank-conf) (p "cust" "c" z-0 c)
            (p "cust" "m" z-0 m) (p "cust" "b" z-0 b)
            (p "merc" "for-bank" z-1
              (enc n cost account bank-conf ncb
                (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
            (p "merc" "bank-conf-commit" z-1
              (hash n (hash ncb bank-conf))) (p "merc" "cost" z-1 cost)
            (p "merc" "n" z-1 n) (p "merc" "ncm" z-1 ncm)
            (p "merc" "item" z-1 item)
            (p "merc" "merc-conf" z-1 merc-conf)
            (p "merc" "mtr" z-1 mtr) (p "merc" "c" z-1 c)
            (p "merc" "m" z-1 m) (p "merc" "b" z-1 b) (prec z-0 0 z-1 0)
            (prec z-1 1 z 0) (uniq-at mtr z-1 1) (fact neq n ncb)
            (fact neq n ncm) (fact neq ncm ncb))))))
  (rule fact-cust-neq0 fact-cust-neq1 fact-cust-neq2)
  (operation encryption-test (added-strand cust 1)
    (sign
      (order c m b cost
        (enc n cost account bank-conf ncb
          (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
      (privk "sig" c)) (0 0))
  (strand-map 0)
  (traces
    ((recv
       (enc
         (payreq c m b (hash cost n) (hash ncm item merc-conf) mtr
           (cat
             (sign
               (order c m b cost
                 (enc n cost account bank-conf ncb
                   (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
               (privk "sig" c))
             (enc n cost account bank-conf ncb
               (hash n (hash ncm item merc-conf)) (pubk "enc" b))))
         (pubk "enc" b)))
      (send
        (enc (hash ncb bank-conf)
          (sign
            (bconf
              (hash c m b n cost (hash n (hash ncm item merc-conf))) btr
              mtr) (privk "sig" b)) (pubk "enc" m))))
    ((send
       (enc n cost item merc-conf ncm (hash n (hash ncb bank-conf))
         (sign
           (order c m b cost
             (enc n cost account bank-conf ncb
               (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
           (privk "sig" c)) (pubk "enc" m)))))
  (label 11)
  (parent 10)
  (unrealized (0 0))
  (maps
    ((0)
      ((merc-conf-decommit (hash ncm item merc-conf)) (account account)
        (cost cost) (n n) (ncb ncb) (bank-conf bank-conf) (btr btr)
        (mtr mtr) (c c) (m m) (b b))))
  (comment "1 in cohort - 1 not yet seen"))

(defskeleton minipay
  (vars (account acct) (cost amount) (n ncb ncm data) (item merchandise)
    (bank-conf btr mtr merc-conf mtr-0 text) (c m b name))
  (defstrand bank 2 (merc-conf-decommit (hash ncm item merc-conf))
    (account account) (cost cost) (n n) (ncb ncb) (bank-conf bank-conf)
    (btr btr) (mtr mtr) (c c) (m m) (b b))
  (defstrand cust 1 (account account) (cost cost) (n n) (ncb ncb)
    (ncm ncm) (item item) (merc-conf merc-conf) (bank-conf bank-conf)
    (c c) (m m) (b b))
  (defstrand merc 2
    (for-bank
      (enc n cost account bank-conf ncb
        (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
    (bank-conf-commit (hash n (hash ncb bank-conf))) (cost cost) (n n)
    (ncm ncm) (item item) (merc-conf merc-conf) (mtr mtr-0) (c c) (m m)
    (b b))
  (precedes ((1 0) (0 0)) ((2 1) (0 0)))
  (non-orig (privk "enc" m) (privk "enc" b) (privk "sig" c)
    (privk "sig" m))
  (uniq-orig btr mtr-0)
  (facts (neq n ncb) (neq n ncm) (neq ncm ncb))
  (goals
    (forall
      ((merc-conf-decommit mesg) (account acct) (cost amount)
        (n ncb data) (bank-conf btr mtr text) (c m b name) (z strd))
      (implies
        (and (p "bank" z 2)
          (p "bank" "merc-conf-decommit" z merc-conf-decommit)
          (p "bank" "account" z account) (p "bank" "cost" z cost)
          (p "bank" "n" z n) (p "bank" "ncb" z ncb)
          (p "bank" "bank-conf" z bank-conf) (p "bank" "btr" z btr)
          (p "bank" "mtr" z mtr) (p "bank" "c" z c) (p "bank" "m" z m)
          (p "bank" "b" z b) (non (privk "enc" m)) (non (privk "enc" b))
          (non (privk "sig" c)) (non (privk "sig" m)) (uniq-at btr z 1))
        (exists
          ((ncm data) (item merchandise) (merc-conf text)
            (z-0 z-1 strd))
          (and (= merc-conf-decommit (hash ncm item merc-conf))
            (p "cust" z-0 1) (p "merc" z-1 2)
            (p "bank" "merc-conf-decommit" z (hash ncm item merc-conf))
            (p "cust" "account" z-0 account) (p "cust" "cost" z-0 cost)
            (p "cust" "n" z-0 n) (p "cust" "ncb" z-0 ncb)
            (p "cust" "ncm" z-0 ncm) (p "cust" "item" z-0 item)
            (p "cust" "merc-conf" z-0 merc-conf)
            (p "cust" "bank-conf" z-0 bank-conf) (p "cust" "c" z-0 c)
            (p "cust" "m" z-0 m) (p "cust" "b" z-0 b)
            (p "merc" "for-bank" z-1
              (enc n cost account bank-conf ncb
                (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
            (p "merc" "bank-conf-commit" z-1
              (hash n (hash ncb bank-conf))) (p "merc" "cost" z-1 cost)
            (p "merc" "n" z-1 n) (p "merc" "ncm" z-1 ncm)
            (p "merc" "item" z-1 item)
            (p "merc" "merc-conf" z-1 merc-conf)
            (p "merc" "mtr" z-1 mtr) (p "merc" "c" z-1 c)
            (p "merc" "m" z-1 m) (p "merc" "b" z-1 b) (prec z-0 0 z-1 0)
            (prec z-1 1 z 0) (uniq-at mtr z-1 1) (fact neq n ncb)
            (fact neq n ncm) (fact neq ncm ncb))))))
  (operation encryption-test (added-strand merc 2)
    (sign
      (order c m b cost
        (enc n cost account bank-conf ncb
          (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
      (privk "sig" c)) (0 0)
    (enc n cost item merc-conf ncm (hash n (hash ncb bank-conf))
      (sign
        (order c m b cost
          (enc n cost account bank-conf ncb
            (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
        (privk "sig" c)) (pubk "enc" m)))
  (strand-map 0 1)
  (traces
    ((recv
       (enc
         (payreq c m b (hash cost n) (hash ncm item merc-conf) mtr
           (cat
             (sign
               (order c m b cost
                 (enc n cost account bank-conf ncb
                   (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
               (privk "sig" c))
             (enc n cost account bank-conf ncb
               (hash n (hash ncm item merc-conf)) (pubk "enc" b))))
         (pubk "enc" b)))
      (send
        (enc (hash ncb bank-conf)
          (sign
            (bconf
              (hash c m b n cost (hash n (hash ncm item merc-conf))) btr
              mtr) (privk "sig" b)) (pubk "enc" m))))
    ((send
       (enc n cost item merc-conf ncm (hash n (hash ncb bank-conf))
         (sign
           (order c m b cost
             (enc n cost account bank-conf ncb
               (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
           (privk "sig" c)) (pubk "enc" m))))
    ((recv
       (enc n cost item merc-conf ncm (hash n (hash ncb bank-conf))
         (sign
           (order c m b cost
             (enc n cost account bank-conf ncb
               (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
           (privk "sig" c)) (pubk "enc" m)))
      (send
        (enc
          (payreq c m b (hash cost n) (hash ncm item merc-conf) mtr-0
            (cat
              (sign
                (order c m b cost
                  (enc n cost account bank-conf ncb
                    (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
                (privk "sig" c))
              (enc n cost account bank-conf ncb
                (hash n (hash ncm item merc-conf)) (pubk "enc" b))))
          (pubk "enc" b)))))
  (label 12)
  (parent 11)
  (unrealized (0 0) (2 0))
  (maps
    ((0)
      ((merc-conf-decommit (hash ncm item merc-conf)) (account account)
        (cost cost) (n n) (ncb ncb) (bank-conf bank-conf) (btr btr)
        (mtr mtr) (c c) (m m) (b b))))
  (comment "2 in cohort - 2 not yet seen"))

(defskeleton minipay
  (vars (account acct) (cost amount) (n ncb ncm data) (item merchandise)
    (bank-conf btr mtr merc-conf mtr-0 text) (c m b name))
  (defstrand bank 2 (merc-conf-decommit (hash ncm item merc-conf))
    (account account) (cost cost) (n n) (ncb ncb) (bank-conf bank-conf)
    (btr btr) (mtr mtr) (c c) (m m) (b b))
  (defstrand cust 1 (account account) (cost cost) (n n) (ncb ncb)
    (ncm ncm) (item item) (merc-conf merc-conf) (bank-conf bank-conf)
    (c c) (m m) (b b))
  (defstrand merc 2
    (for-bank
      (enc n cost account bank-conf ncb
        (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
    (bank-conf-commit (hash n (hash ncb bank-conf))) (cost cost) (n n)
    (ncm ncm) (item item) (merc-conf merc-conf) (mtr mtr-0) (c c) (m m)
    (b b))
  (precedes ((1 0) (2 0)) ((2 1) (0 0)))
  (non-orig (privk "enc" m) (privk "enc" b) (privk "sig" c)
    (privk "sig" m))
  (uniq-orig btr mtr-0)
  (facts (neq n ncb) (neq n ncm) (neq ncm ncb))
  (goals
    (forall
      ((merc-conf-decommit mesg) (account acct) (cost amount)
        (n ncb data) (bank-conf btr mtr text) (c m b name) (z strd))
      (implies
        (and (p "bank" z 2)
          (p "bank" "merc-conf-decommit" z merc-conf-decommit)
          (p "bank" "account" z account) (p "bank" "cost" z cost)
          (p "bank" "n" z n) (p "bank" "ncb" z ncb)
          (p "bank" "bank-conf" z bank-conf) (p "bank" "btr" z btr)
          (p "bank" "mtr" z mtr) (p "bank" "c" z c) (p "bank" "m" z m)
          (p "bank" "b" z b) (non (privk "enc" m)) (non (privk "enc" b))
          (non (privk "sig" c)) (non (privk "sig" m)) (uniq-at btr z 1))
        (exists
          ((ncm data) (item merchandise) (merc-conf text)
            (z-0 z-1 strd))
          (and (= merc-conf-decommit (hash ncm item merc-conf))
            (p "cust" z-0 1) (p "merc" z-1 2)
            (p "bank" "merc-conf-decommit" z (hash ncm item merc-conf))
            (p "cust" "account" z-0 account) (p "cust" "cost" z-0 cost)
            (p "cust" "n" z-0 n) (p "cust" "ncb" z-0 ncb)
            (p "cust" "ncm" z-0 ncm) (p "cust" "item" z-0 item)
            (p "cust" "merc-conf" z-0 merc-conf)
            (p "cust" "bank-conf" z-0 bank-conf) (p "cust" "c" z-0 c)
            (p "cust" "m" z-0 m) (p "cust" "b" z-0 b)
            (p "merc" "for-bank" z-1
              (enc n cost account bank-conf ncb
                (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
            (p "merc" "bank-conf-commit" z-1
              (hash n (hash ncb bank-conf))) (p "merc" "cost" z-1 cost)
            (p "merc" "n" z-1 n) (p "merc" "ncm" z-1 ncm)
            (p "merc" "item" z-1 item)
            (p "merc" "merc-conf" z-1 merc-conf)
            (p "merc" "mtr" z-1 mtr) (p "merc" "c" z-1 c)
            (p "merc" "m" z-1 m) (p "merc" "b" z-1 b) (prec z-0 0 z-1 0)
            (prec z-1 1 z 0) (uniq-at mtr z-1 1) (fact neq n ncb)
            (fact neq n ncm) (fact neq ncm ncb))))))
  (operation encryption-test (displaced 3 1 cust 1)
    (sign
      (order c m b cost
        (enc n cost account bank-conf ncb
          (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
      (privk "sig" c)) (2 0))
  (strand-map 0 1 2)
  (traces
    ((recv
       (enc
         (payreq c m b (hash cost n) (hash ncm item merc-conf) mtr
           (cat
             (sign
               (order c m b cost
                 (enc n cost account bank-conf ncb
                   (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
               (privk "sig" c))
             (enc n cost account bank-conf ncb
               (hash n (hash ncm item merc-conf)) (pubk "enc" b))))
         (pubk "enc" b)))
      (send
        (enc (hash ncb bank-conf)
          (sign
            (bconf
              (hash c m b n cost (hash n (hash ncm item merc-conf))) btr
              mtr) (privk "sig" b)) (pubk "enc" m))))
    ((send
       (enc n cost item merc-conf ncm (hash n (hash ncb bank-conf))
         (sign
           (order c m b cost
             (enc n cost account bank-conf ncb
               (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
           (privk "sig" c)) (pubk "enc" m))))
    ((recv
       (enc n cost item merc-conf ncm (hash n (hash ncb bank-conf))
         (sign
           (order c m b cost
             (enc n cost account bank-conf ncb
               (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
           (privk "sig" c)) (pubk "enc" m)))
      (send
        (enc
          (payreq c m b (hash cost n) (hash ncm item merc-conf) mtr-0
            (cat
              (sign
                (order c m b cost
                  (enc n cost account bank-conf ncb
                    (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
                (privk "sig" c))
              (enc n cost account bank-conf ncb
                (hash n (hash ncm item merc-conf)) (pubk "enc" b))))
          (pubk "enc" b)))))
  (label 13)
  (parent 12)
  (unrealized (0 0))
  (maps
    ((0)
      ((merc-conf-decommit (hash ncm item merc-conf)) (account account)
        (cost cost) (n n) (ncb ncb) (bank-conf bank-conf) (btr btr)
        (mtr mtr) (c c) (m m) (b b))))
  (comment "1 in cohort - 1 not yet seen"))

(defskeleton minipay
  (vars (account acct) (cost amount) (n ncb ncm data) (item merchandise)
    (bank-conf btr mtr merc-conf mtr-0 text) (c m b name))
  (defstrand bank 2 (merc-conf-decommit (hash ncm item merc-conf))
    (account account) (cost cost) (n n) (ncb ncb) (bank-conf bank-conf)
    (btr btr) (mtr mtr) (c c) (m m) (b b))
  (defstrand cust 1 (account account) (cost cost) (n n) (ncb ncb)
    (ncm ncm) (item item) (merc-conf merc-conf) (bank-conf bank-conf)
    (c c) (m m) (b b))
  (defstrand merc 2
    (for-bank
      (enc n cost account bank-conf ncb
        (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
    (bank-conf-commit (hash n (hash ncb bank-conf))) (cost cost) (n n)
    (ncm ncm) (item item) (merc-conf merc-conf) (mtr mtr-0) (c c) (m m)
    (b b))
  (defstrand cust 1 (account account) (cost cost) (n n) (ncb ncb)
    (ncm ncm) (item item) (merc-conf merc-conf) (bank-conf bank-conf)
    (c c) (m m) (b b))
  (precedes ((1 0) (0 0)) ((2 1) (0 0)) ((3 0) (2 0)))
  (non-orig (privk "enc" m) (privk "enc" b) (privk "sig" c)
    (privk "sig" m))
  (uniq-orig btr mtr-0)
  (facts (neq n ncb) (neq n ncm) (neq ncm ncb))
  (goals
    (forall
      ((merc-conf-decommit mesg) (account acct) (cost amount)
        (n ncb data) (bank-conf btr mtr text) (c m b name) (z strd))
      (implies
        (and (p "bank" z 2)
          (p "bank" "merc-conf-decommit" z merc-conf-decommit)
          (p "bank" "account" z account) (p "bank" "cost" z cost)
          (p "bank" "n" z n) (p "bank" "ncb" z ncb)
          (p "bank" "bank-conf" z bank-conf) (p "bank" "btr" z btr)
          (p "bank" "mtr" z mtr) (p "bank" "c" z c) (p "bank" "m" z m)
          (p "bank" "b" z b) (non (privk "enc" m)) (non (privk "enc" b))
          (non (privk "sig" c)) (non (privk "sig" m)) (uniq-at btr z 1))
        (exists
          ((ncm data) (item merchandise) (merc-conf text)
            (z-0 z-1 strd))
          (and (= merc-conf-decommit (hash ncm item merc-conf))
            (p "cust" z-0 1) (p "merc" z-1 2)
            (p "bank" "merc-conf-decommit" z (hash ncm item merc-conf))
            (p "cust" "account" z-0 account) (p "cust" "cost" z-0 cost)
            (p "cust" "n" z-0 n) (p "cust" "ncb" z-0 ncb)
            (p "cust" "ncm" z-0 ncm) (p "cust" "item" z-0 item)
            (p "cust" "merc-conf" z-0 merc-conf)
            (p "cust" "bank-conf" z-0 bank-conf) (p "cust" "c" z-0 c)
            (p "cust" "m" z-0 m) (p "cust" "b" z-0 b)
            (p "merc" "for-bank" z-1
              (enc n cost account bank-conf ncb
                (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
            (p "merc" "bank-conf-commit" z-1
              (hash n (hash ncb bank-conf))) (p "merc" "cost" z-1 cost)
            (p "merc" "n" z-1 n) (p "merc" "ncm" z-1 ncm)
            (p "merc" "item" z-1 item)
            (p "merc" "merc-conf" z-1 merc-conf)
            (p "merc" "mtr" z-1 mtr) (p "merc" "c" z-1 c)
            (p "merc" "m" z-1 m) (p "merc" "b" z-1 b) (prec z-0 0 z-1 0)
            (prec z-1 1 z 0) (uniq-at mtr z-1 1) (fact neq n ncb)
            (fact neq n ncm) (fact neq ncm ncb))))))
  (operation encryption-test (added-strand cust 1)
    (sign
      (order c m b cost
        (enc n cost account bank-conf ncb
          (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
      (privk "sig" c)) (2 0))
  (strand-map 0 1 2)
  (traces
    ((recv
       (enc
         (payreq c m b (hash cost n) (hash ncm item merc-conf) mtr
           (cat
             (sign
               (order c m b cost
                 (enc n cost account bank-conf ncb
                   (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
               (privk "sig" c))
             (enc n cost account bank-conf ncb
               (hash n (hash ncm item merc-conf)) (pubk "enc" b))))
         (pubk "enc" b)))
      (send
        (enc (hash ncb bank-conf)
          (sign
            (bconf
              (hash c m b n cost (hash n (hash ncm item merc-conf))) btr
              mtr) (privk "sig" b)) (pubk "enc" m))))
    ((send
       (enc n cost item merc-conf ncm (hash n (hash ncb bank-conf))
         (sign
           (order c m b cost
             (enc n cost account bank-conf ncb
               (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
           (privk "sig" c)) (pubk "enc" m))))
    ((recv
       (enc n cost item merc-conf ncm (hash n (hash ncb bank-conf))
         (sign
           (order c m b cost
             (enc n cost account bank-conf ncb
               (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
           (privk "sig" c)) (pubk "enc" m)))
      (send
        (enc
          (payreq c m b (hash cost n) (hash ncm item merc-conf) mtr-0
            (cat
              (sign
                (order c m b cost
                  (enc n cost account bank-conf ncb
                    (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
                (privk "sig" c))
              (enc n cost account bank-conf ncb
                (hash n (hash ncm item merc-conf)) (pubk "enc" b))))
          (pubk "enc" b))))
    ((send
       (enc n cost item merc-conf ncm (hash n (hash ncb bank-conf))
         (sign
           (order c m b cost
             (enc n cost account bank-conf ncb
               (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
           (privk "sig" c)) (pubk "enc" m)))))
  (label 14)
  (parent 12)
  (unrealized (0 0))
  (maps
    ((0)
      ((merc-conf-decommit (hash ncm item merc-conf)) (account account)
        (cost cost) (n n) (ncb ncb) (bank-conf bank-conf) (btr btr)
        (mtr mtr) (c c) (m m) (b b))))
  (comment "1 in cohort - 1 not yet seen"))

(defskeleton minipay
  (vars (account acct) (cost amount) (n ncb ncm data) (item merchandise)
    (bank-conf btr merc-conf mtr text) (c m b name))
  (defstrand bank 2 (merc-conf-decommit (hash ncm item merc-conf))
    (account account) (cost cost) (n n) (ncb ncb) (bank-conf bank-conf)
    (btr btr) (mtr mtr) (c c) (m m) (b b))
  (defstrand cust 1 (account account) (cost cost) (n n) (ncb ncb)
    (ncm ncm) (item item) (merc-conf merc-conf) (bank-conf bank-conf)
    (c c) (m m) (b b))
  (defstrand merc 2
    (for-bank
      (enc n cost account bank-conf ncb
        (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
    (bank-conf-commit (hash n (hash ncb bank-conf))) (cost cost) (n n)
    (ncm ncm) (item item) (merc-conf merc-conf) (mtr mtr) (c c) (m m)
    (b b))
  (precedes ((1 0) (2 0)) ((2 1) (0 0)))
  (non-orig (privk "enc" m) (privk "enc" b) (privk "sig" c)
    (privk "sig" m))
  (uniq-orig btr mtr)
  (facts (neq n ncb) (neq n ncm) (neq ncm ncb))
  (goals
    (forall
      ((merc-conf-decommit mesg) (account acct) (cost amount)
        (n ncb data) (bank-conf btr mtr text) (c m b name) (z strd))
      (implies
        (and (p "bank" z 2)
          (p "bank" "merc-conf-decommit" z merc-conf-decommit)
          (p "bank" "account" z account) (p "bank" "cost" z cost)
          (p "bank" "n" z n) (p "bank" "ncb" z ncb)
          (p "bank" "bank-conf" z bank-conf) (p "bank" "btr" z btr)
          (p "bank" "mtr" z mtr) (p "bank" "c" z c) (p "bank" "m" z m)
          (p "bank" "b" z b) (non (privk "enc" m)) (non (privk "enc" b))
          (non (privk "sig" c)) (non (privk "sig" m)) (uniq-at btr z 1))
        (exists
          ((ncm data) (item merchandise) (merc-conf text)
            (z-0 z-1 strd))
          (and (= merc-conf-decommit (hash ncm item merc-conf))
            (p "cust" z-0 1) (p "merc" z-1 2)
            (p "bank" "merc-conf-decommit" z (hash ncm item merc-conf))
            (p "cust" "account" z-0 account) (p "cust" "cost" z-0 cost)
            (p "cust" "n" z-0 n) (p "cust" "ncb" z-0 ncb)
            (p "cust" "ncm" z-0 ncm) (p "cust" "item" z-0 item)
            (p "cust" "merc-conf" z-0 merc-conf)
            (p "cust" "bank-conf" z-0 bank-conf) (p "cust" "c" z-0 c)
            (p "cust" "m" z-0 m) (p "cust" "b" z-0 b)
            (p "merc" "for-bank" z-1
              (enc n cost account bank-conf ncb
                (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
            (p "merc" "bank-conf-commit" z-1
              (hash n (hash ncb bank-conf))) (p "merc" "cost" z-1 cost)
            (p "merc" "n" z-1 n) (p "merc" "ncm" z-1 ncm)
            (p "merc" "item" z-1 item)
            (p "merc" "merc-conf" z-1 merc-conf)
            (p "merc" "mtr" z-1 mtr) (p "merc" "c" z-1 c)
            (p "merc" "m" z-1 m) (p "merc" "b" z-1 b) (prec z-0 0 z-1 0)
            (prec z-1 1 z 0) (uniq-at mtr z-1 1) (fact neq n ncb)
            (fact neq n ncm) (fact neq ncm ncb))))))
  (operation encryption-test (contracted (mtr-0 mtr))
    (sign
      (order c m b cost
        (enc n cost account bank-conf ncb
          (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
      (privk "sig" c)) (0 0)
    (enc n cost item merc-conf ncm (hash n (hash ncb bank-conf))
      (sign
        (order c m b cost
          (enc n cost account bank-conf ncb
            (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
        (privk "sig" c)) (pubk "enc" m))
    (enc
      (payreq c m b (hash cost n) (hash ncm item merc-conf) mtr
        (cat
          (sign
            (order c m b cost
              (enc n cost account bank-conf ncb
                (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
            (privk "sig" c))
          (enc n cost account bank-conf ncb
            (hash n (hash ncm item merc-conf)) (pubk "enc" b))))
      (pubk "enc" b)))
  (strand-map 0 1 2)
  (traces
    ((recv
       (enc
         (payreq c m b (hash cost n) (hash ncm item merc-conf) mtr
           (cat
             (sign
               (order c m b cost
                 (enc n cost account bank-conf ncb
                   (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
               (privk "sig" c))
             (enc n cost account bank-conf ncb
               (hash n (hash ncm item merc-conf)) (pubk "enc" b))))
         (pubk "enc" b)))
      (send
        (enc (hash ncb bank-conf)
          (sign
            (bconf
              (hash c m b n cost (hash n (hash ncm item merc-conf))) btr
              mtr) (privk "sig" b)) (pubk "enc" m))))
    ((send
       (enc n cost item merc-conf ncm (hash n (hash ncb bank-conf))
         (sign
           (order c m b cost
             (enc n cost account bank-conf ncb
               (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
           (privk "sig" c)) (pubk "enc" m))))
    ((recv
       (enc n cost item merc-conf ncm (hash n (hash ncb bank-conf))
         (sign
           (order c m b cost
             (enc n cost account bank-conf ncb
               (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
           (privk "sig" c)) (pubk "enc" m)))
      (send
        (enc
          (payreq c m b (hash cost n) (hash ncm item merc-conf) mtr
            (cat
              (sign
                (order c m b cost
                  (enc n cost account bank-conf ncb
                    (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
                (privk "sig" c))
              (enc n cost account bank-conf ncb
                (hash n (hash ncm item merc-conf)) (pubk "enc" b))))
          (pubk "enc" b)))))
  (label 15)
  (parent 13)
  (realized)
  (shape)
  (satisfies yes)
  (maps
    ((0)
      ((merc-conf-decommit (hash ncm item merc-conf)) (account account)
        (cost cost) (n n) (ncb ncb) (bank-conf bank-conf) (btr btr)
        (mtr mtr) (c c) (m m) (b b))))
  (origs (mtr (2 1)) (btr (0 1))))

(defskeleton minipay
  (vars (account acct) (cost amount) (n ncb ncm data) (item merchandise)
    (bank-conf btr merc-conf mtr text) (c m b name))
  (defstrand bank 2 (merc-conf-decommit (hash ncm item merc-conf))
    (account account) (cost cost) (n n) (ncb ncb) (bank-conf bank-conf)
    (btr btr) (mtr mtr) (c c) (m m) (b b))
  (defstrand cust 1 (account account) (cost cost) (n n) (ncb ncb)
    (ncm ncm) (item item) (merc-conf merc-conf) (bank-conf bank-conf)
    (c c) (m m) (b b))
  (defstrand merc 2
    (for-bank
      (enc n cost account bank-conf ncb
        (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
    (bank-conf-commit (hash n (hash ncb bank-conf))) (cost cost) (n n)
    (ncm ncm) (item item) (merc-conf merc-conf) (mtr mtr) (c c) (m m)
    (b b))
  (defstrand cust 1 (account account) (cost cost) (n n) (ncb ncb)
    (ncm ncm) (item item) (merc-conf merc-conf) (bank-conf bank-conf)
    (c c) (m m) (b b))
  (precedes ((1 0) (0 0)) ((2 1) (0 0)) ((3 0) (2 0)))
  (non-orig (privk "enc" m) (privk "enc" b) (privk "sig" c)
    (privk "sig" m))
  (uniq-orig btr mtr)
  (facts (neq n ncb) (neq n ncm) (neq ncm ncb))
  (goals
    (forall
      ((merc-conf-decommit mesg) (account acct) (cost amount)
        (n ncb data) (bank-conf btr mtr text) (c m b name) (z strd))
      (implies
        (and (p "bank" z 2)
          (p "bank" "merc-conf-decommit" z merc-conf-decommit)
          (p "bank" "account" z account) (p "bank" "cost" z cost)
          (p "bank" "n" z n) (p "bank" "ncb" z ncb)
          (p "bank" "bank-conf" z bank-conf) (p "bank" "btr" z btr)
          (p "bank" "mtr" z mtr) (p "bank" "c" z c) (p "bank" "m" z m)
          (p "bank" "b" z b) (non (privk "enc" m)) (non (privk "enc" b))
          (non (privk "sig" c)) (non (privk "sig" m)) (uniq-at btr z 1))
        (exists
          ((ncm data) (item merchandise) (merc-conf text)
            (z-0 z-1 strd))
          (and (= merc-conf-decommit (hash ncm item merc-conf))
            (p "cust" z-0 1) (p "merc" z-1 2)
            (p "bank" "merc-conf-decommit" z (hash ncm item merc-conf))
            (p "cust" "account" z-0 account) (p "cust" "cost" z-0 cost)
            (p "cust" "n" z-0 n) (p "cust" "ncb" z-0 ncb)
            (p "cust" "ncm" z-0 ncm) (p "cust" "item" z-0 item)
            (p "cust" "merc-conf" z-0 merc-conf)
            (p "cust" "bank-conf" z-0 bank-conf) (p "cust" "c" z-0 c)
            (p "cust" "m" z-0 m) (p "cust" "b" z-0 b)
            (p "merc" "for-bank" z-1
              (enc n cost account bank-conf ncb
                (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
            (p "merc" "bank-conf-commit" z-1
              (hash n (hash ncb bank-conf))) (p "merc" "cost" z-1 cost)
            (p "merc" "n" z-1 n) (p "merc" "ncm" z-1 ncm)
            (p "merc" "item" z-1 item)
            (p "merc" "merc-conf" z-1 merc-conf)
            (p "merc" "mtr" z-1 mtr) (p "merc" "c" z-1 c)
            (p "merc" "m" z-1 m) (p "merc" "b" z-1 b) (prec z-0 0 z-1 0)
            (prec z-1 1 z 0) (uniq-at mtr z-1 1) (fact neq n ncb)
            (fact neq n ncm) (fact neq ncm ncb))))))
  (operation encryption-test (contracted (mtr-0 mtr))
    (sign
      (order c m b cost
        (enc n cost account bank-conf ncb
          (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
      (privk "sig" c)) (0 0)
    (enc n cost item merc-conf ncm (hash n (hash ncb bank-conf))
      (sign
        (order c m b cost
          (enc n cost account bank-conf ncb
            (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
        (privk "sig" c)) (pubk "enc" m))
    (enc
      (payreq c m b (hash cost n) (hash ncm item merc-conf) mtr
        (cat
          (sign
            (order c m b cost
              (enc n cost account bank-conf ncb
                (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
            (privk "sig" c))
          (enc n cost account bank-conf ncb
            (hash n (hash ncm item merc-conf)) (pubk "enc" b))))
      (pubk "enc" b)))
  (strand-map 0 1 2 3)
  (traces
    ((recv
       (enc
         (payreq c m b (hash cost n) (hash ncm item merc-conf) mtr
           (cat
             (sign
               (order c m b cost
                 (enc n cost account bank-conf ncb
                   (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
               (privk "sig" c))
             (enc n cost account bank-conf ncb
               (hash n (hash ncm item merc-conf)) (pubk "enc" b))))
         (pubk "enc" b)))
      (send
        (enc (hash ncb bank-conf)
          (sign
            (bconf
              (hash c m b n cost (hash n (hash ncm item merc-conf))) btr
              mtr) (privk "sig" b)) (pubk "enc" m))))
    ((send
       (enc n cost item merc-conf ncm (hash n (hash ncb bank-conf))
         (sign
           (order c m b cost
             (enc n cost account bank-conf ncb
               (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
           (privk "sig" c)) (pubk "enc" m))))
    ((recv
       (enc n cost item merc-conf ncm (hash n (hash ncb bank-conf))
         (sign
           (order c m b cost
             (enc n cost account bank-conf ncb
               (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
           (privk "sig" c)) (pubk "enc" m)))
      (send
        (enc
          (payreq c m b (hash cost n) (hash ncm item merc-conf) mtr
            (cat
              (sign
                (order c m b cost
                  (enc n cost account bank-conf ncb
                    (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
                (privk "sig" c))
              (enc n cost account bank-conf ncb
                (hash n (hash ncm item merc-conf)) (pubk "enc" b))))
          (pubk "enc" b))))
    ((send
       (enc n cost item merc-conf ncm (hash n (hash ncb bank-conf))
         (sign
           (order c m b cost
             (enc n cost account bank-conf ncb
               (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
           (privk "sig" c)) (pubk "enc" m)))))
  (label 16)
  (parent 14)
  (realized)
  (seen 15)
  (seen-ops (15 (homomorphism-check 0 3 2)))
  (satisfies yes)
  (maps
    ((0)
      ((merc-conf-decommit (hash ncm item merc-conf)) (account account)
        (cost cost) (n n) (ncb ncb) (bank-conf bank-conf) (btr btr)
        (mtr mtr) (c c) (m m) (b b))))
  (origs (mtr (2 1)) (btr (0 1))))

(comment "Nothing left to do")

(defprotocol minipay basic
  (defrole cust
    (vars (c m b name) (cost amount) (item merchandise)
      (merc-conf bank-conf btr mtr text) (account acct)
      (n ncb ncm data))
    (trace
      (send
        (enc n cost item merc-conf ncm (hash n (hash ncb bank-conf))
          (sign
            (order c m b cost
              (enc n cost account bank-conf ncb
                (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
            (privk "sig" c)) (pubk "enc" m)))
      (recv
        (sign
          (bconf (hash c m b n cost (hash n (hash ncm item merc-conf)))
            btr mtr) (privk "sig" b)))
      (recv
        (sign
          (mconf (hash c m b n item cost (hash n (hash ncb bank-conf)))
            btr mtr) (privk "sig" m))))
    (facts (neq n ncb) (neq n ncm) (neq ncm ncb)))
  (defrole merc
    (vars (c m b name) (cost amount) (item merchandise)
      (merc-conf btr mtr text) (n ncm data)
      (for-bank bank-conf-commit bank-conf-decommit mesg))
    (trace
      (recv
        (enc n cost item merc-conf ncm bank-conf-commit
          (sign (order c m b cost for-bank) (privk "sig" c))
          (pubk "enc" m)))
      (send
        (enc
          (payreq c m b (hash cost n) (hash ncm item merc-conf) mtr
            (cat (sign (order c m b cost for-bank) (privk "sig" c))
              for-bank)) (pubk "enc" b)))
      (recv
        (enc bank-conf-decommit
          (sign
            (bconf
              (hash c m b n cost (hash n (hash ncm item merc-conf))) btr
              mtr) (privk "sig" b)) (pubk "enc" m)))
      (send
        (sign
          (bconf (hash c m b n cost (hash n (hash ncm item merc-conf)))
            btr mtr) (privk "sig" b)))
      (send
        (sign
          (mconf (hash c m b n item cost (hash n bank-conf-decommit))
            btr mtr) (privk "sig" m))))
    (uniq-orig mtr))
  (defrole bank
    (vars (c m b name) (cost amount) (bank-conf btr mtr text)
      (merc-conf-decommit mesg) (account acct) (n ncb data))
    (trace
      (recv
        (enc
          (payreq c m b (hash cost n) merc-conf-decommit mtr
            (cat
              (sign
                (order c m b cost
                  (enc n cost account bank-conf ncb
                    (hash n merc-conf-decommit) (pubk "enc" b)))
                (privk "sig" c))
              (enc n cost account bank-conf ncb
                (hash n merc-conf-decommit) (pubk "enc" b))))
          (pubk "enc" b)))
      (send
        (enc (hash ncb bank-conf)
          (sign
            (bconf (hash c m b n cost (hash n merc-conf-decommit)) btr
              mtr) (privk "sig" b)) (pubk "enc" m))))
    (uniq-orig btr))
  (defrule cheq-merc-4
    (forall
      ((z strd) (n data) (bank-conf-decommit bank-conf-commit mesg))
      (implies
        (and (p "merc" z (idx 4)) (p "merc" "n" z n)
          (p "merc" "bank-conf-decommit" z bank-conf-decommit)
          (p "merc" "bank-conf-commit" z bank-conf-commit))
        (= bank-conf-commit (hash n bank-conf-decommit)))))
  (defgenrule neqRl_indx
    (forall ((x indx)) (implies (fact neq x x) (false))))
  (defgenrule neqRl_strd
    (forall ((x strd)) (implies (fact neq x x) (false))))
  (defgenrule neqRl_mesg
    (forall ((x mesg)) (implies (fact neq x x) (false))))
  (defgenrule fact-cust-neq2
    (forall ((z strd) (ncb n data))
      (implies
        (and (p "cust" z (idx 1)) (p "cust" "n" z n)
          (p "cust" "ncb" z ncb)) (fact neq n ncb))))
  (defgenrule fact-cust-neq1
    (forall ((z strd) (ncm n data))
      (implies
        (and (p "cust" z (idx 1)) (p "cust" "n" z n)
          (p "cust" "ncm" z ncm)) (fact neq n ncm))))
  (defgenrule fact-cust-neq0
    (forall ((z strd) (ncb ncm data))
      (implies
        (and (p "cust" z (idx 1)) (p "cust" "ncm" z ncm)
          (p "cust" "ncb" z ncb)) (fact neq ncm ncb))))
  (defgenrule neqRl_indx
    (forall ((x indx)) (implies (fact neq x x) (false))))
  (defgenrule neqRl_strd
    (forall ((x strd)) (implies (fact neq x x) (false))))
  (defgenrule neqRl_mesg
    (forall ((x mesg)) (implies (fact neq x x) (false))))
  (defgenrule fact-cust-neq2
    (forall ((z strd) (ncb n data))
      (implies
        (and (p "cust" z (idx 1)) (p "cust" "n" z n)
          (p "cust" "ncb" z ncb)) (fact neq n ncb))))
  (defgenrule fact-cust-neq1
    (forall ((z strd) (ncm n data))
      (implies
        (and (p "cust" z (idx 1)) (p "cust" "n" z n)
          (p "cust" "ncm" z ncm)) (fact neq n ncm))))
  (defgenrule fact-cust-neq0
    (forall ((z strd) (ncb ncm data))
      (implies
        (and (p "cust" z (idx 1)) (p "cust" "ncm" z ncm)
          (p "cust" "ncb" z ncb)) (fact neq ncm ncb))))
  (lang (acct atom) (amount atom) (merchandise atom) (sign sign)
    (order (tuple 5)) (bconf (tuple 3)) (mconf (tuple 3))
    (payreq (tuple 7))))

(defskeleton minipay
  (vars (merc-conf-decommit mesg) (account acct) (cost amount)
    (n ncb data) (bank-conf btr mtr text) (c m b name))
  (defstrand bank 2 (merc-conf-decommit merc-conf-decommit)
    (account account) (cost cost) (n n) (ncb ncb) (bank-conf bank-conf)
    (btr btr) (mtr mtr) (c c) (m m) (b b))
  (non-orig (privk "enc" m) (privk "sig" c))
  (uniq-orig btr)
  (goals
    (forall
      ((merc-conf-decommit mesg) (account acct) (cost amount)
        (n ncb data) (bank-conf btr mtr text) (c m b name) (z strd))
      (implies
        (and (p "bank" z 2)
          (p "bank" "merc-conf-decommit" z merc-conf-decommit)
          (p "bank" "account" z account) (p "bank" "cost" z cost)
          (p "bank" "n" z n) (p "bank" "ncb" z ncb)
          (p "bank" "bank-conf" z bank-conf) (p "bank" "btr" z btr)
          (p "bank" "mtr" z mtr) (p "bank" "c" z c) (p "bank" "m" z m)
          (p "bank" "b" z b) (non (privk "enc" m)) (non (privk "sig" c))
          (uniq-at btr z 1))
        (exists
          ((ncm data) (item merchandise) (merc-conf mtr-0 text)
            (z-0 z-1 strd))
          (and (= merc-conf-decommit (hash ncm item merc-conf))
            (p "cust" z-0 1) (p "merc" z-1 2)
            (p "bank" "merc-conf-decommit" z (hash ncm item merc-conf))
            (p "cust" "account" z-0 account) (p "cust" "cost" z-0 cost)
            (p "cust" "n" z-0 n) (p "cust" "ncb" z-0 ncb)
            (p "cust" "ncm" z-0 ncm) (p "cust" "item" z-0 item)
            (p "cust" "merc-conf" z-0 merc-conf)
            (p "cust" "bank-conf" z-0 bank-conf) (p "cust" "c" z-0 c)
            (p "cust" "m" z-0 m) (p "cust" "b" z-0 b)
            (p "merc" "for-bank" z-1
              (enc n cost account bank-conf ncb
                (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
            (p "merc" "bank-conf-commit" z-1
              (hash n (hash ncb bank-conf))) (p "merc" "cost" z-1 cost)
            (p "merc" "n" z-1 n) (p "merc" "ncm" z-1 ncm)
            (p "merc" "item" z-1 item)
            (p "merc" "merc-conf" z-1 merc-conf)
            (p "merc" "mtr" z-1 mtr-0) (p "merc" "c" z-1 c)
            (p "merc" "m" z-1 m) (p "merc" "b" z-1 b) (prec z-0 0 z-1 0)
            (prec z-1 1 z 0) (uniq-at mtr-0 z-1 1) (fact neq n ncb)
            (fact neq n ncm) (fact neq ncm ncb))))))
  (traces
    ((recv
       (enc
         (payreq c m b (hash cost n) merc-conf-decommit mtr
           (cat
             (sign
               (order c m b cost
                 (enc n cost account bank-conf ncb
                   (hash n merc-conf-decommit) (pubk "enc" b)))
               (privk "sig" c))
             (enc n cost account bank-conf ncb
               (hash n merc-conf-decommit) (pubk "enc" b))))
         (pubk "enc" b)))
      (send
        (enc (hash ncb bank-conf)
          (sign
            (bconf (hash c m b n cost (hash n merc-conf-decommit)) btr
              mtr) (privk "sig" b)) (pubk "enc" m)))))
  (label 17)
  (unrealized (0 0))
  (maps
    ((0)
      ((merc-conf-decommit merc-conf-decommit) (account account)
        (cost cost) (n n) (ncb ncb) (bank-conf bank-conf) (btr btr)
        (mtr mtr) (c c) (m m) (b b))))
  (origs (btr (0 1)))
  (comment "1 in cohort - 1 not yet seen"))

(defskeleton minipay
  (vars (account acct) (cost amount) (n ncb ncm data) (item merchandise)
    (bank-conf btr mtr merc-conf text) (c m b name))
  (defstrand bank 2 (merc-conf-decommit (hash ncm item merc-conf))
    (account account) (cost cost) (n n) (ncb ncb) (bank-conf bank-conf)
    (btr btr) (mtr mtr) (c c) (m m) (b b))
  (defstrand cust 1 (account account) (cost cost) (n n) (ncb ncb)
    (ncm ncm) (item item) (merc-conf merc-conf) (bank-conf bank-conf)
    (c c) (m m) (b b))
  (precedes ((1 0) (0 0)))
  (non-orig (privk "enc" m) (privk "sig" c))
  (uniq-orig btr)
  (facts (neq n ncb) (neq n ncm) (neq ncm ncb))
  (goals
    (forall
      ((merc-conf-decommit mesg) (account acct) (cost amount)
        (n ncb data) (bank-conf btr mtr text) (c m b name) (z strd))
      (implies
        (and (p "bank" z 2)
          (p "bank" "merc-conf-decommit" z merc-conf-decommit)
          (p "bank" "account" z account) (p "bank" "cost" z cost)
          (p "bank" "n" z n) (p "bank" "ncb" z ncb)
          (p "bank" "bank-conf" z bank-conf) (p "bank" "btr" z btr)
          (p "bank" "mtr" z mtr) (p "bank" "c" z c) (p "bank" "m" z m)
          (p "bank" "b" z b) (non (privk "enc" m)) (non (privk "sig" c))
          (uniq-at btr z 1))
        (exists
          ((ncm data) (item merchandise) (merc-conf mtr-0 text)
            (z-0 z-1 strd))
          (and (= merc-conf-decommit (hash ncm item merc-conf))
            (p "cust" z-0 1) (p "merc" z-1 2)
            (p "bank" "merc-conf-decommit" z (hash ncm item merc-conf))
            (p "cust" "account" z-0 account) (p "cust" "cost" z-0 cost)
            (p "cust" "n" z-0 n) (p "cust" "ncb" z-0 ncb)
            (p "cust" "ncm" z-0 ncm) (p "cust" "item" z-0 item)
            (p "cust" "merc-conf" z-0 merc-conf)
            (p "cust" "bank-conf" z-0 bank-conf) (p "cust" "c" z-0 c)
            (p "cust" "m" z-0 m) (p "cust" "b" z-0 b)
            (p "merc" "for-bank" z-1
              (enc n cost account bank-conf ncb
                (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
            (p "merc" "bank-conf-commit" z-1
              (hash n (hash ncb bank-conf))) (p "merc" "cost" z-1 cost)
            (p "merc" "n" z-1 n) (p "merc" "ncm" z-1 ncm)
            (p "merc" "item" z-1 item)
            (p "merc" "merc-conf" z-1 merc-conf)
            (p "merc" "mtr" z-1 mtr-0) (p "merc" "c" z-1 c)
            (p "merc" "m" z-1 m) (p "merc" "b" z-1 b) (prec z-0 0 z-1 0)
            (prec z-1 1 z 0) (uniq-at mtr-0 z-1 1) (fact neq n ncb)
            (fact neq n ncm) (fact neq ncm ncb))))))
  (rule fact-cust-neq0 fact-cust-neq1 fact-cust-neq2)
  (operation encryption-test (added-strand cust 1)
    (sign
      (order c m b cost
        (enc n cost account bank-conf ncb
          (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
      (privk "sig" c)) (0 0))
  (strand-map 0)
  (traces
    ((recv
       (enc
         (payreq c m b (hash cost n) (hash ncm item merc-conf) mtr
           (cat
             (sign
               (order c m b cost
                 (enc n cost account bank-conf ncb
                   (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
               (privk "sig" c))
             (enc n cost account bank-conf ncb
               (hash n (hash ncm item merc-conf)) (pubk "enc" b))))
         (pubk "enc" b)))
      (send
        (enc (hash ncb bank-conf)
          (sign
            (bconf
              (hash c m b n cost (hash n (hash ncm item merc-conf))) btr
              mtr) (privk "sig" b)) (pubk "enc" m))))
    ((send
       (enc n cost item merc-conf ncm (hash n (hash ncb bank-conf))
         (sign
           (order c m b cost
             (enc n cost account bank-conf ncb
               (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
           (privk "sig" c)) (pubk "enc" m)))))
  (label 18)
  (parent 17)
  (unrealized (0 0))
  (maps
    ((0)
      ((merc-conf-decommit (hash ncm item merc-conf)) (account account)
        (cost cost) (n n) (ncb ncb) (bank-conf bank-conf) (btr btr)
        (mtr mtr) (c c) (m m) (b b))))
  (comment "1 in cohort - 1 not yet seen"))

(defskeleton minipay
  (vars (account acct) (cost amount) (n ncb ncm data) (item merchandise)
    (bank-conf btr mtr merc-conf mtr-0 text) (c m b name))
  (defstrand bank 2 (merc-conf-decommit (hash ncm item merc-conf))
    (account account) (cost cost) (n n) (ncb ncb) (bank-conf bank-conf)
    (btr btr) (mtr mtr) (c c) (m m) (b b))
  (defstrand cust 1 (account account) (cost cost) (n n) (ncb ncb)
    (ncm ncm) (item item) (merc-conf merc-conf) (bank-conf bank-conf)
    (c c) (m m) (b b))
  (defstrand merc 2
    (for-bank
      (enc n cost account bank-conf ncb
        (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
    (bank-conf-commit (hash n (hash ncb bank-conf))) (cost cost) (n n)
    (ncm ncm) (item item) (merc-conf merc-conf) (mtr mtr-0) (c c) (m m)
    (b b))
  (precedes ((1 0) (0 0)) ((2 1) (0 0)))
  (non-orig (privk "enc" m) (privk "sig" c))
  (uniq-orig btr mtr-0)
  (facts (neq n ncb) (neq n ncm) (neq ncm ncb))
  (goals
    (forall
      ((merc-conf-decommit mesg) (account acct) (cost amount)
        (n ncb data) (bank-conf btr mtr text) (c m b name) (z strd))
      (implies
        (and (p "bank" z 2)
          (p "bank" "merc-conf-decommit" z merc-conf-decommit)
          (p "bank" "account" z account) (p "bank" "cost" z cost)
          (p "bank" "n" z n) (p "bank" "ncb" z ncb)
          (p "bank" "bank-conf" z bank-conf) (p "bank" "btr" z btr)
          (p "bank" "mtr" z mtr) (p "bank" "c" z c) (p "bank" "m" z m)
          (p "bank" "b" z b) (non (privk "enc" m)) (non (privk "sig" c))
          (uniq-at btr z 1))
        (exists
          ((ncm data) (item merchandise) (merc-conf mtr-0 text)
            (z-0 z-1 strd))
          (and (= merc-conf-decommit (hash ncm item merc-conf))
            (p "cust" z-0 1) (p "merc" z-1 2)
            (p "bank" "merc-conf-decommit" z (hash ncm item merc-conf))
            (p "cust" "account" z-0 account) (p "cust" "cost" z-0 cost)
            (p "cust" "n" z-0 n) (p "cust" "ncb" z-0 ncb)
            (p "cust" "ncm" z-0 ncm) (p "cust" "item" z-0 item)
            (p "cust" "merc-conf" z-0 merc-conf)
            (p "cust" "bank-conf" z-0 bank-conf) (p "cust" "c" z-0 c)
            (p "cust" "m" z-0 m) (p "cust" "b" z-0 b)
            (p "merc" "for-bank" z-1
              (enc n cost account bank-conf ncb
                (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
            (p "merc" "bank-conf-commit" z-1
              (hash n (hash ncb bank-conf))) (p "merc" "cost" z-1 cost)
            (p "merc" "n" z-1 n) (p "merc" "ncm" z-1 ncm)
            (p "merc" "item" z-1 item)
            (p "merc" "merc-conf" z-1 merc-conf)
            (p "merc" "mtr" z-1 mtr-0) (p "merc" "c" z-1 c)
            (p "merc" "m" z-1 m) (p "merc" "b" z-1 b) (prec z-0 0 z-1 0)
            (prec z-1 1 z 0) (uniq-at mtr-0 z-1 1) (fact neq n ncb)
            (fact neq n ncm) (fact neq ncm ncb))))))
  (operation encryption-test (added-strand merc 2)
    (sign
      (order c m b cost
        (enc n cost account bank-conf ncb
          (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
      (privk "sig" c)) (0 0)
    (enc n cost item merc-conf ncm (hash n (hash ncb bank-conf))
      (sign
        (order c m b cost
          (enc n cost account bank-conf ncb
            (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
        (privk "sig" c)) (pubk "enc" m)))
  (strand-map 0 1)
  (traces
    ((recv
       (enc
         (payreq c m b (hash cost n) (hash ncm item merc-conf) mtr
           (cat
             (sign
               (order c m b cost
                 (enc n cost account bank-conf ncb
                   (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
               (privk "sig" c))
             (enc n cost account bank-conf ncb
               (hash n (hash ncm item merc-conf)) (pubk "enc" b))))
         (pubk "enc" b)))
      (send
        (enc (hash ncb bank-conf)
          (sign
            (bconf
              (hash c m b n cost (hash n (hash ncm item merc-conf))) btr
              mtr) (privk "sig" b)) (pubk "enc" m))))
    ((send
       (enc n cost item merc-conf ncm (hash n (hash ncb bank-conf))
         (sign
           (order c m b cost
             (enc n cost account bank-conf ncb
               (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
           (privk "sig" c)) (pubk "enc" m))))
    ((recv
       (enc n cost item merc-conf ncm (hash n (hash ncb bank-conf))
         (sign
           (order c m b cost
             (enc n cost account bank-conf ncb
               (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
           (privk "sig" c)) (pubk "enc" m)))
      (send
        (enc
          (payreq c m b (hash cost n) (hash ncm item merc-conf) mtr-0
            (cat
              (sign
                (order c m b cost
                  (enc n cost account bank-conf ncb
                    (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
                (privk "sig" c))
              (enc n cost account bank-conf ncb
                (hash n (hash ncm item merc-conf)) (pubk "enc" b))))
          (pubk "enc" b)))))
  (label 19)
  (parent 18)
  (unrealized (2 0))
  (maps
    ((0)
      ((merc-conf-decommit (hash ncm item merc-conf)) (account account)
        (cost cost) (n n) (ncb ncb) (bank-conf bank-conf) (btr btr)
        (mtr mtr) (c c) (m m) (b b))))
  (comment "2 in cohort - 2 not yet seen"))

(defskeleton minipay
  (vars (account acct) (cost amount) (n ncb ncm data) (item merchandise)
    (bank-conf btr mtr merc-conf mtr-0 text) (c m b name))
  (defstrand bank 2 (merc-conf-decommit (hash ncm item merc-conf))
    (account account) (cost cost) (n n) (ncb ncb) (bank-conf bank-conf)
    (btr btr) (mtr mtr) (c c) (m m) (b b))
  (defstrand cust 1 (account account) (cost cost) (n n) (ncb ncb)
    (ncm ncm) (item item) (merc-conf merc-conf) (bank-conf bank-conf)
    (c c) (m m) (b b))
  (defstrand merc 2
    (for-bank
      (enc n cost account bank-conf ncb
        (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
    (bank-conf-commit (hash n (hash ncb bank-conf))) (cost cost) (n n)
    (ncm ncm) (item item) (merc-conf merc-conf) (mtr mtr-0) (c c) (m m)
    (b b))
  (precedes ((1 0) (2 0)) ((2 1) (0 0)))
  (non-orig (privk "enc" m) (privk "sig" c))
  (uniq-orig btr mtr-0)
  (facts (neq n ncb) (neq n ncm) (neq ncm ncb))
  (goals
    (forall
      ((merc-conf-decommit mesg) (account acct) (cost amount)
        (n ncb data) (bank-conf btr mtr text) (c m b name) (z strd))
      (implies
        (and (p "bank" z 2)
          (p "bank" "merc-conf-decommit" z merc-conf-decommit)
          (p "bank" "account" z account) (p "bank" "cost" z cost)
          (p "bank" "n" z n) (p "bank" "ncb" z ncb)
          (p "bank" "bank-conf" z bank-conf) (p "bank" "btr" z btr)
          (p "bank" "mtr" z mtr) (p "bank" "c" z c) (p "bank" "m" z m)
          (p "bank" "b" z b) (non (privk "enc" m)) (non (privk "sig" c))
          (uniq-at btr z 1))
        (exists
          ((ncm data) (item merchandise) (merc-conf mtr-0 text)
            (z-0 z-1 strd))
          (and (= merc-conf-decommit (hash ncm item merc-conf))
            (p "cust" z-0 1) (p "merc" z-1 2)
            (p "bank" "merc-conf-decommit" z (hash ncm item merc-conf))
            (p "cust" "account" z-0 account) (p "cust" "cost" z-0 cost)
            (p "cust" "n" z-0 n) (p "cust" "ncb" z-0 ncb)
            (p "cust" "ncm" z-0 ncm) (p "cust" "item" z-0 item)
            (p "cust" "merc-conf" z-0 merc-conf)
            (p "cust" "bank-conf" z-0 bank-conf) (p "cust" "c" z-0 c)
            (p "cust" "m" z-0 m) (p "cust" "b" z-0 b)
            (p "merc" "for-bank" z-1
              (enc n cost account bank-conf ncb
                (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
            (p "merc" "bank-conf-commit" z-1
              (hash n (hash ncb bank-conf))) (p "merc" "cost" z-1 cost)
            (p "merc" "n" z-1 n) (p "merc" "ncm" z-1 ncm)
            (p "merc" "item" z-1 item)
            (p "merc" "merc-conf" z-1 merc-conf)
            (p "merc" "mtr" z-1 mtr-0) (p "merc" "c" z-1 c)
            (p "merc" "m" z-1 m) (p "merc" "b" z-1 b) (prec z-0 0 z-1 0)
            (prec z-1 1 z 0) (uniq-at mtr-0 z-1 1) (fact neq n ncb)
            (fact neq n ncm) (fact neq ncm ncb))))))
  (operation encryption-test (displaced 3 1 cust 1)
    (sign
      (order c m b cost
        (enc n cost account bank-conf ncb
          (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
      (privk "sig" c)) (2 0))
  (strand-map 0 1 2)
  (traces
    ((recv
       (enc
         (payreq c m b (hash cost n) (hash ncm item merc-conf) mtr
           (cat
             (sign
               (order c m b cost
                 (enc n cost account bank-conf ncb
                   (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
               (privk "sig" c))
             (enc n cost account bank-conf ncb
               (hash n (hash ncm item merc-conf)) (pubk "enc" b))))
         (pubk "enc" b)))
      (send
        (enc (hash ncb bank-conf)
          (sign
            (bconf
              (hash c m b n cost (hash n (hash ncm item merc-conf))) btr
              mtr) (privk "sig" b)) (pubk "enc" m))))
    ((send
       (enc n cost item merc-conf ncm (hash n (hash ncb bank-conf))
         (sign
           (order c m b cost
             (enc n cost account bank-conf ncb
               (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
           (privk "sig" c)) (pubk "enc" m))))
    ((recv
       (enc n cost item merc-conf ncm (hash n (hash ncb bank-conf))
         (sign
           (order c m b cost
             (enc n cost account bank-conf ncb
               (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
           (privk "sig" c)) (pubk "enc" m)))
      (send
        (enc
          (payreq c m b (hash cost n) (hash ncm item merc-conf) mtr-0
            (cat
              (sign
                (order c m b cost
                  (enc n cost account bank-conf ncb
                    (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
                (privk "sig" c))
              (enc n cost account bank-conf ncb
                (hash n (hash ncm item merc-conf)) (pubk "enc" b))))
          (pubk "enc" b)))))
  (label 20)
  (parent 19)
  (realized)
  (shape)
  (satisfies yes)
  (maps
    ((0)
      ((merc-conf-decommit (hash ncm item merc-conf)) (account account)
        (cost cost) (n n) (ncb ncb) (bank-conf bank-conf) (btr btr)
        (mtr mtr) (c c) (m m) (b b))))
  (origs (mtr-0 (2 1)) (btr (0 1))))

(defskeleton minipay
  (vars (account acct) (cost amount) (n ncb ncm data) (item merchandise)
    (bank-conf btr mtr merc-conf mtr-0 text) (c m b name))
  (defstrand bank 2 (merc-conf-decommit (hash ncm item merc-conf))
    (account account) (cost cost) (n n) (ncb ncb) (bank-conf bank-conf)
    (btr btr) (mtr mtr) (c c) (m m) (b b))
  (defstrand cust 1 (account account) (cost cost) (n n) (ncb ncb)
    (ncm ncm) (item item) (merc-conf merc-conf) (bank-conf bank-conf)
    (c c) (m m) (b b))
  (defstrand merc 2
    (for-bank
      (enc n cost account bank-conf ncb
        (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
    (bank-conf-commit (hash n (hash ncb bank-conf))) (cost cost) (n n)
    (ncm ncm) (item item) (merc-conf merc-conf) (mtr mtr-0) (c c) (m m)
    (b b))
  (defstrand cust 1 (account account) (cost cost) (n n) (ncb ncb)
    (ncm ncm) (item item) (merc-conf merc-conf) (bank-conf bank-conf)
    (c c) (m m) (b b))
  (precedes ((1 0) (0 0)) ((2 1) (0 0)) ((3 0) (2 0)))
  (non-orig (privk "enc" m) (privk "sig" c))
  (uniq-orig btr mtr-0)
  (facts (neq n ncb) (neq n ncm) (neq ncm ncb))
  (goals
    (forall
      ((merc-conf-decommit mesg) (account acct) (cost amount)
        (n ncb data) (bank-conf btr mtr text) (c m b name) (z strd))
      (implies
        (and (p "bank" z 2)
          (p "bank" "merc-conf-decommit" z merc-conf-decommit)
          (p "bank" "account" z account) (p "bank" "cost" z cost)
          (p "bank" "n" z n) (p "bank" "ncb" z ncb)
          (p "bank" "bank-conf" z bank-conf) (p "bank" "btr" z btr)
          (p "bank" "mtr" z mtr) (p "bank" "c" z c) (p "bank" "m" z m)
          (p "bank" "b" z b) (non (privk "enc" m)) (non (privk "sig" c))
          (uniq-at btr z 1))
        (exists
          ((ncm data) (item merchandise) (merc-conf mtr-0 text)
            (z-0 z-1 strd))
          (and (= merc-conf-decommit (hash ncm item merc-conf))
            (p "cust" z-0 1) (p "merc" z-1 2)
            (p "bank" "merc-conf-decommit" z (hash ncm item merc-conf))
            (p "cust" "account" z-0 account) (p "cust" "cost" z-0 cost)
            (p "cust" "n" z-0 n) (p "cust" "ncb" z-0 ncb)
            (p "cust" "ncm" z-0 ncm) (p "cust" "item" z-0 item)
            (p "cust" "merc-conf" z-0 merc-conf)
            (p "cust" "bank-conf" z-0 bank-conf) (p "cust" "c" z-0 c)
            (p "cust" "m" z-0 m) (p "cust" "b" z-0 b)
            (p "merc" "for-bank" z-1
              (enc n cost account bank-conf ncb
                (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
            (p "merc" "bank-conf-commit" z-1
              (hash n (hash ncb bank-conf))) (p "merc" "cost" z-1 cost)
            (p "merc" "n" z-1 n) (p "merc" "ncm" z-1 ncm)
            (p "merc" "item" z-1 item)
            (p "merc" "merc-conf" z-1 merc-conf)
            (p "merc" "mtr" z-1 mtr-0) (p "merc" "c" z-1 c)
            (p "merc" "m" z-1 m) (p "merc" "b" z-1 b) (prec z-0 0 z-1 0)
            (prec z-1 1 z 0) (uniq-at mtr-0 z-1 1) (fact neq n ncb)
            (fact neq n ncm) (fact neq ncm ncb))))))
  (operation encryption-test (added-strand cust 1)
    (sign
      (order c m b cost
        (enc n cost account bank-conf ncb
          (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
      (privk "sig" c)) (2 0))
  (strand-map 0 1 2)
  (traces
    ((recv
       (enc
         (payreq c m b (hash cost n) (hash ncm item merc-conf) mtr
           (cat
             (sign
               (order c m b cost
                 (enc n cost account bank-conf ncb
                   (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
               (privk "sig" c))
             (enc n cost account bank-conf ncb
               (hash n (hash ncm item merc-conf)) (pubk "enc" b))))
         (pubk "enc" b)))
      (send
        (enc (hash ncb bank-conf)
          (sign
            (bconf
              (hash c m b n cost (hash n (hash ncm item merc-conf))) btr
              mtr) (privk "sig" b)) (pubk "enc" m))))
    ((send
       (enc n cost item merc-conf ncm (hash n (hash ncb bank-conf))
         (sign
           (order c m b cost
             (enc n cost account bank-conf ncb
               (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
           (privk "sig" c)) (pubk "enc" m))))
    ((recv
       (enc n cost item merc-conf ncm (hash n (hash ncb bank-conf))
         (sign
           (order c m b cost
             (enc n cost account bank-conf ncb
               (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
           (privk "sig" c)) (pubk "enc" m)))
      (send
        (enc
          (payreq c m b (hash cost n) (hash ncm item merc-conf) mtr-0
            (cat
              (sign
                (order c m b cost
                  (enc n cost account bank-conf ncb
                    (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
                (privk "sig" c))
              (enc n cost account bank-conf ncb
                (hash n (hash ncm item merc-conf)) (pubk "enc" b))))
          (pubk "enc" b))))
    ((send
       (enc n cost item merc-conf ncm (hash n (hash ncb bank-conf))
         (sign
           (order c m b cost
             (enc n cost account bank-conf ncb
               (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
           (privk "sig" c)) (pubk "enc" m)))))
  (label 21)
  (parent 19)
  (realized)
  (seen 20)
  (seen-ops (20 (homomorphism-check 0 3 2)))
  (satisfies yes)
  (maps
    ((0)
      ((merc-conf-decommit (hash ncm item merc-conf)) (account account)
        (cost cost) (n n) (ncb ncb) (bank-conf bank-conf) (btr btr)
        (mtr mtr) (c c) (m m) (b b))))
  (origs (mtr-0 (2 1)) (btr (0 1))))

(comment "Nothing left to do")

(defprotocol minipay basic
  (defrole cust
    (vars (c m b name) (cost amount) (item merchandise)
      (merc-conf bank-conf btr mtr text) (account acct)
      (n ncb ncm data))
    (trace
      (send
        (enc n cost item merc-conf ncm (hash n (hash ncb bank-conf))
          (sign
            (order c m b cost
              (enc n cost account bank-conf ncb
                (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
            (privk "sig" c)) (pubk "enc" m)))
      (recv
        (sign
          (bconf (hash c m b n cost (hash n (hash ncm item merc-conf)))
            btr mtr) (privk "sig" b)))
      (recv
        (sign
          (mconf (hash c m b n item cost (hash n (hash ncb bank-conf)))
            btr mtr) (privk "sig" m))))
    (facts (neq n ncb) (neq n ncm) (neq ncm ncb)))
  (defrole merc
    (vars (c m b name) (cost amount) (item merchandise)
      (merc-conf btr mtr text) (n ncm data)
      (for-bank bank-conf-commit bank-conf-decommit mesg))
    (trace
      (recv
        (enc n cost item merc-conf ncm bank-conf-commit
          (sign (order c m b cost for-bank) (privk "sig" c))
          (pubk "enc" m)))
      (send
        (enc
          (payreq c m b (hash cost n) (hash ncm item merc-conf) mtr
            (cat (sign (order c m b cost for-bank) (privk "sig" c))
              for-bank)) (pubk "enc" b)))
      (recv
        (enc bank-conf-decommit
          (sign
            (bconf
              (hash c m b n cost (hash n (hash ncm item merc-conf))) btr
              mtr) (privk "sig" b)) (pubk "enc" m)))
      (send
        (sign
          (bconf (hash c m b n cost (hash n (hash ncm item merc-conf)))
            btr mtr) (privk "sig" b)))
      (send
        (sign
          (mconf (hash c m b n item cost (hash n bank-conf-decommit))
            btr mtr) (privk "sig" m))))
    (uniq-orig mtr))
  (defrole bank
    (vars (c m b name) (cost amount) (bank-conf btr mtr text)
      (merc-conf-decommit mesg) (account acct) (n ncb data))
    (trace
      (recv
        (enc
          (payreq c m b (hash cost n) merc-conf-decommit mtr
            (cat
              (sign
                (order c m b cost
                  (enc n cost account bank-conf ncb
                    (hash n merc-conf-decommit) (pubk "enc" b)))
                (privk "sig" c))
              (enc n cost account bank-conf ncb
                (hash n merc-conf-decommit) (pubk "enc" b))))
          (pubk "enc" b)))
      (send
        (enc (hash ncb bank-conf)
          (sign
            (bconf (hash c m b n cost (hash n merc-conf-decommit)) btr
              mtr) (privk "sig" b)) (pubk "enc" m))))
    (uniq-orig btr))
  (defrule cheq-merc-4
    (forall
      ((z strd) (n data) (bank-conf-decommit bank-conf-commit mesg))
      (implies
        (and (p "merc" z (idx 4)) (p "merc" "n" z n)
          (p "merc" "bank-conf-decommit" z bank-conf-decommit)
          (p "merc" "bank-conf-commit" z bank-conf-commit))
        (= bank-conf-commit (hash n bank-conf-decommit)))))
  (defgenrule neqRl_indx
    (forall ((x indx)) (implies (fact neq x x) (false))))
  (defgenrule neqRl_strd
    (forall ((x strd)) (implies (fact neq x x) (false))))
  (defgenrule neqRl_mesg
    (forall ((x mesg)) (implies (fact neq x x) (false))))
  (defgenrule fact-cust-neq2
    (forall ((z strd) (ncb n data))
      (implies
        (and (p "cust" z (idx 1)) (p "cust" "n" z n)
          (p "cust" "ncb" z ncb)) (fact neq n ncb))))
  (defgenrule fact-cust-neq1
    (forall ((z strd) (ncm n data))
      (implies
        (and (p "cust" z (idx 1)) (p "cust" "n" z n)
          (p "cust" "ncm" z ncm)) (fact neq n ncm))))
  (defgenrule fact-cust-neq0
    (forall ((z strd) (ncb ncm data))
      (implies
        (and (p "cust" z (idx 1)) (p "cust" "ncm" z ncm)
          (p "cust" "ncb" z ncb)) (fact neq ncm ncb))))
  (defgenrule neqRl_indx
    (forall ((x indx)) (implies (fact neq x x) (false))))
  (defgenrule neqRl_strd
    (forall ((x strd)) (implies (fact neq x x) (false))))
  (defgenrule neqRl_mesg
    (forall ((x mesg)) (implies (fact neq x x) (false))))
  (defgenrule fact-cust-neq2
    (forall ((z strd) (ncb n data))
      (implies
        (and (p "cust" z (idx 1)) (p "cust" "n" z n)
          (p "cust" "ncb" z ncb)) (fact neq n ncb))))
  (defgenrule fact-cust-neq1
    (forall ((z strd) (ncm n data))
      (implies
        (and (p "cust" z (idx 1)) (p "cust" "n" z n)
          (p "cust" "ncm" z ncm)) (fact neq n ncm))))
  (defgenrule fact-cust-neq0
    (forall ((z strd) (ncb ncm data))
      (implies
        (and (p "cust" z (idx 1)) (p "cust" "ncm" z ncm)
          (p "cust" "ncb" z ncb)) (fact neq ncm ncb))))
  (lang (acct atom) (amount atom) (merchandise atom) (sign sign)
    (order (tuple 5)) (bconf (tuple 3)) (mconf (tuple 3))
    (payreq (tuple 7))))

(defskeleton minipay
  (vars (account acct) (cost amount) (n ncb ncm data) (item merchandise)
    (bank-conf btr mtr merc-conf mtr-0 btr-0 mtr-1 text) (c m b name))
  (defstrand bank 2 (merc-conf-decommit (hash ncm item merc-conf))
    (account account) (cost cost) (n n) (ncb ncb) (bank-conf bank-conf)
    (btr btr) (mtr mtr) (c c) (m m) (b b))
  (defstrand cust 3 (account account) (cost cost) (n n) (ncb ncb)
    (ncm ncm) (item item) (merc-conf merc-conf) (bank-conf bank-conf)
    (btr btr-0) (mtr mtr-1) (c c) (m m) (b b))
  (defstrand merc 2
    (for-bank
      (enc n cost account bank-conf ncb
        (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
    (bank-conf-commit (hash n (hash ncb bank-conf))) (cost cost) (n n)
    (ncm ncm) (item item) (merc-conf merc-conf) (mtr mtr-0) (c c) (m m)
    (b b))
  (precedes ((1 0) (2 0)) ((2 1) (0 0)))
  (non-orig (privk "enc" m) (privk "sig" c) (privk "sig" m)
    (privk "sig" b))
  (uniq-orig n ncb ncm btr mtr-0)
  (facts (neq ncm ncb) (neq n ncm) (neq n ncb))
  (goals
    (forall
      ((account acct) (cost amount) (n ncb ncm data) (item merchandise)
        (bank-conf btr mtr merc-conf mtr-0 btr-0 mtr-1 text)
        (c m b name) (z z-0 z-1 strd))
      (implies
        (and (p "bank" z 2) (p "cust" z-0 3) (p "merc" z-1 2)
          (p "bank" "merc-conf-decommit" z (hash ncm item merc-conf))
          (p "bank" "account" z account) (p "bank" "cost" z cost)
          (p "bank" "n" z n) (p "bank" "ncb" z ncb)
          (p "bank" "bank-conf" z bank-conf) (p "bank" "btr" z btr)
          (p "bank" "mtr" z mtr) (p "bank" "c" z c) (p "bank" "m" z m)
          (p "bank" "b" z b) (p "cust" "account" z-0 account)
          (p "cust" "cost" z-0 cost) (p "cust" "n" z-0 n)
          (p "cust" "ncb" z-0 ncb) (p "cust" "ncm" z-0 ncm)
          (p "cust" "item" z-0 item)
          (p "cust" "merc-conf" z-0 merc-conf)
          (p "cust" "bank-conf" z-0 bank-conf)
          (p "cust" "btr" z-0 btr-0) (p "cust" "mtr" z-0 mtr-1)
          (p "cust" "c" z-0 c) (p "cust" "m" z-0 m) (p "cust" "b" z-0 b)
          (p "merc" "for-bank" z-1
            (enc n cost account bank-conf ncb
              (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
          (p "merc" "bank-conf-commit" z-1
            (hash n (hash ncb bank-conf))) (p "merc" "cost" z-1 cost)
          (p "merc" "n" z-1 n) (p "merc" "ncm" z-1 ncm)
          (p "merc" "item" z-1 item)
          (p "merc" "merc-conf" z-1 merc-conf)
          (p "merc" "mtr" z-1 mtr-0) (p "merc" "c" z-1 c)
          (p "merc" "m" z-1 m) (p "merc" "b" z-1 b) (prec z-0 0 z-1 0)
          (prec z-1 1 z 0) (non (privk "enc" m)) (non (privk "sig" c))
          (non (privk "sig" m)) (non (privk "sig" b)) (uniq-at btr z 1)
          (uniq-at mtr-0 z-1 1) (uniq-at ncm z-0 0) (uniq-at n z-0 0)
          (uniq-at ncb z-0 0) (fact neq n ncb) (fact neq n ncm)
          (fact neq ncm ncb))
        (or
          (and (= mtr-0 mtr) (= btr-0 btr) (= mtr-1 mtr)
            (p "merc" z-1 5) (p "cust" "btr" z-0 btr)
            (p "cust" "mtr" z-0 mtr)
            (p "merc" "bank-conf-decommit" z-1 (hash ncb bank-conf))
            (p "merc" "btr" z-1 btr) (p "merc" "mtr" z-1 mtr)
            (prec z 1 z-1 2) (prec z-1 3 z-0 1) (prec z-1 4 z-0 2)
            (uniq-at mtr z-1 1))
          (exists ((z-2 strd))
            (and (= btr-0 btr) (= mtr-1 mtr) (p "merc" z-2 5)
              (p "cust" "btr" z-0 btr) (p "cust" "mtr" z-0 mtr)
              (p "merc" "for-bank" z-2
                (enc n cost account bank-conf ncb
                  (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
              (p "merc" "bank-conf-commit" z-2
                (hash n (hash ncb bank-conf)))
              (p "merc" "bank-conf-decommit" z-2 (hash ncb bank-conf))
              (p "merc" "cost" z-2 cost) (p "merc" "n" z-2 n)
              (p "merc" "ncm" z-2 ncm) (p "merc" "item" z-2 item)
              (p "merc" "merc-conf" z-2 merc-conf)
              (p "merc" "btr" z-2 btr) (p "merc" "mtr" z-2 mtr)
              (p "merc" "c" z-2 c) (p "merc" "m" z-2 m)
              (p "merc" "b" z-2 b) (prec z 1 z-2 2) (prec z-0 0 z-2 0)
              (prec z-2 1 z 0) (prec z-2 3 z-0 1) (prec z-2 4 z-0 2)
              (uniq-at mtr z-2 1)))
          (exists ((z-2 strd))
            (and (= mtr-1 mtr-0) (p "bank" z-2 2) (p "merc" z-1 5)
              (p "cust" "mtr" z-0 mtr-0)
              (p "bank" "merc-conf-decommit" z-2
                (hash ncm item merc-conf))
              (p "bank" "account" z-2 account)
              (p "bank" "cost" z-2 cost) (p "bank" "n" z-2 n)
              (p "bank" "ncb" z-2 ncb)
              (p "bank" "bank-conf" z-2 bank-conf)
              (p "bank" "btr" z-2 btr-0) (p "bank" "mtr" z-2 mtr-0)
              (p "bank" "c" z-2 c) (p "bank" "m" z-2 m)
              (p "bank" "b" z-2 b)
              (p "merc" "bank-conf-decommit" z-1 (hash ncb bank-conf))
              (p "merc" "btr" z-1 btr-0) (prec z-2 1 z-1 2)
              (prec z-1 1 z-2 0) (prec z-1 3 z-0 1) (prec z-1 4 z-0 2)
              (uniq-at btr-0 z-2 1)))
          (exists ((z-2 z-3 strd))
            (and (p "bank" z-2 2) (p "merc" z-3 5)
              (p "bank" "merc-conf-decommit" z-2
                (hash ncm item merc-conf))
              (p "bank" "account" z-2 account)
              (p "bank" "cost" z-2 cost) (p "bank" "n" z-2 n)
              (p "bank" "ncb" z-2 ncb)
              (p "bank" "bank-conf" z-2 bank-conf)
              (p "bank" "btr" z-2 btr-0) (p "bank" "mtr" z-2 mtr-1)
              (p "bank" "c" z-2 c) (p "bank" "m" z-2 m)
              (p "bank" "b" z-2 b)
              (p "merc" "for-bank" z-3
                (enc n cost account bank-conf ncb
                  (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
              (p "merc" "bank-conf-commit" z-3
                (hash n (hash ncb bank-conf)))
              (p "merc" "bank-conf-decommit" z-3 (hash ncb bank-conf))
              (p "merc" "cost" z-3 cost) (p "merc" "n" z-3 n)
              (p "merc" "ncm" z-3 ncm) (p "merc" "item" z-3 item)
              (p "merc" "merc-conf" z-3 merc-conf)
              (p "merc" "btr" z-3 btr-0) (p "merc" "mtr" z-3 mtr-1)
              (p "merc" "c" z-3 c) (p "merc" "m" z-3 m)
              (p "merc" "b" z-3 b) (prec z-0 0 z-3 0) (prec z-2 1 z-3 2)
              (prec z-3 1 z-2 0) (prec z-3 3 z-0 1) (prec z-3 4 z-0 2)
              (uniq-at mtr-1 z-3 1) (uniq-at btr-0 z-2 1)))))))
  (traces
    ((recv
       (enc
         (payreq c m b (hash cost n) (hash ncm item merc-conf) mtr
           (cat
             (sign
               (order c m b cost
                 (enc n cost account bank-conf ncb
                   (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
               (privk "sig" c))
             (enc n cost account bank-conf ncb
               (hash n (hash ncm item merc-conf)) (pubk "enc" b))))
         (pubk "enc" b)))
      (send
        (enc (hash ncb bank-conf)
          (sign
            (bconf
              (hash c m b n cost (hash n (hash ncm item merc-conf))) btr
              mtr) (privk "sig" b)) (pubk "enc" m))))
    ((send
       (enc n cost item merc-conf ncm (hash n (hash ncb bank-conf))
         (sign
           (order c m b cost
             (enc n cost account bank-conf ncb
               (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
           (privk "sig" c)) (pubk "enc" m)))
      (recv
        (sign
          (bconf (hash c m b n cost (hash n (hash ncm item merc-conf)))
            btr-0 mtr-1) (privk "sig" b)))
      (recv
        (sign
          (mconf (hash c m b n item cost (hash n (hash ncb bank-conf)))
            btr-0 mtr-1) (privk "sig" m))))
    ((recv
       (enc n cost item merc-conf ncm (hash n (hash ncb bank-conf))
         (sign
           (order c m b cost
             (enc n cost account bank-conf ncb
               (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
           (privk "sig" c)) (pubk "enc" m)))
      (send
        (enc
          (payreq c m b (hash cost n) (hash ncm item merc-conf) mtr-0
            (cat
              (sign
                (order c m b cost
                  (enc n cost account bank-conf ncb
                    (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
                (privk "sig" c))
              (enc n cost account bank-conf ncb
                (hash n (hash ncm item merc-conf)) (pubk "enc" b))))
          (pubk "enc" b)))))
  (label 22)
  (unrealized (1 1) (1 2))
  (maps
    ((0 1 2)
      ((account account) (cost cost) (n n) (ncb ncb) (ncm ncm)
        (item item) (bank-conf bank-conf) (btr btr) (mtr mtr)
        (merc-conf merc-conf) (mtr-0 mtr-0) (btr-0 btr-0) (mtr-1 mtr-1)
        (c c) (m m) (b b))))
  (origs (ncb (1 0)) (n (1 0)) (ncm (1 0)) (mtr-0 (2 1)) (btr (0 1)))
  (comment "2 in cohort - 2 not yet seen"))

(defskeleton minipay
  (vars (account acct) (cost amount) (n ncb ncm data) (item merchandise)
    (bank-conf btr mtr merc-conf mtr-0 text) (c m b name))
  (defstrand bank 2 (merc-conf-decommit (hash ncm item merc-conf))
    (account account) (cost cost) (n n) (ncb ncb) (bank-conf bank-conf)
    (btr btr) (mtr mtr) (c c) (m m) (b b))
  (defstrand cust 3 (account account) (cost cost) (n n) (ncb ncb)
    (ncm ncm) (item item) (merc-conf merc-conf) (bank-conf bank-conf)
    (btr btr) (mtr mtr) (c c) (m m) (b b))
  (defstrand merc 2
    (for-bank
      (enc n cost account bank-conf ncb
        (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
    (bank-conf-commit (hash n (hash ncb bank-conf))) (cost cost) (n n)
    (ncm ncm) (item item) (merc-conf merc-conf) (mtr mtr-0) (c c) (m m)
    (b b))
  (precedes ((0 1) (1 1)) ((1 0) (2 0)) ((2 1) (0 0)))
  (non-orig (privk "enc" m) (privk "sig" c) (privk "sig" m)
    (privk "sig" b))
  (uniq-orig n ncb ncm btr mtr-0)
  (facts (neq ncm ncb) (neq n ncm) (neq n ncb))
  (goals
    (forall
      ((account acct) (cost amount) (n ncb ncm data) (item merchandise)
        (bank-conf btr mtr merc-conf mtr-0 btr-0 mtr-1 text)
        (c m b name) (z z-0 z-1 strd))
      (implies
        (and (p "bank" z 2) (p "cust" z-0 3) (p "merc" z-1 2)
          (p "bank" "merc-conf-decommit" z (hash ncm item merc-conf))
          (p "bank" "account" z account) (p "bank" "cost" z cost)
          (p "bank" "n" z n) (p "bank" "ncb" z ncb)
          (p "bank" "bank-conf" z bank-conf) (p "bank" "btr" z btr)
          (p "bank" "mtr" z mtr) (p "bank" "c" z c) (p "bank" "m" z m)
          (p "bank" "b" z b) (p "cust" "account" z-0 account)
          (p "cust" "cost" z-0 cost) (p "cust" "n" z-0 n)
          (p "cust" "ncb" z-0 ncb) (p "cust" "ncm" z-0 ncm)
          (p "cust" "item" z-0 item)
          (p "cust" "merc-conf" z-0 merc-conf)
          (p "cust" "bank-conf" z-0 bank-conf)
          (p "cust" "btr" z-0 btr-0) (p "cust" "mtr" z-0 mtr-1)
          (p "cust" "c" z-0 c) (p "cust" "m" z-0 m) (p "cust" "b" z-0 b)
          (p "merc" "for-bank" z-1
            (enc n cost account bank-conf ncb
              (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
          (p "merc" "bank-conf-commit" z-1
            (hash n (hash ncb bank-conf))) (p "merc" "cost" z-1 cost)
          (p "merc" "n" z-1 n) (p "merc" "ncm" z-1 ncm)
          (p "merc" "item" z-1 item)
          (p "merc" "merc-conf" z-1 merc-conf)
          (p "merc" "mtr" z-1 mtr-0) (p "merc" "c" z-1 c)
          (p "merc" "m" z-1 m) (p "merc" "b" z-1 b) (prec z-0 0 z-1 0)
          (prec z-1 1 z 0) (non (privk "enc" m)) (non (privk "sig" c))
          (non (privk "sig" m)) (non (privk "sig" b)) (uniq-at btr z 1)
          (uniq-at mtr-0 z-1 1) (uniq-at ncm z-0 0) (uniq-at n z-0 0)
          (uniq-at ncb z-0 0) (fact neq n ncb) (fact neq n ncm)
          (fact neq ncm ncb))
        (or
          (and (= mtr-0 mtr) (= btr-0 btr) (= mtr-1 mtr)
            (p "merc" z-1 5) (p "cust" "btr" z-0 btr)
            (p "cust" "mtr" z-0 mtr)
            (p "merc" "bank-conf-decommit" z-1 (hash ncb bank-conf))
            (p "merc" "btr" z-1 btr) (p "merc" "mtr" z-1 mtr)
            (prec z 1 z-1 2) (prec z-1 3 z-0 1) (prec z-1 4 z-0 2)
            (uniq-at mtr z-1 1))
          (exists ((z-2 strd))
            (and (= btr-0 btr) (= mtr-1 mtr) (p "merc" z-2 5)
              (p "cust" "btr" z-0 btr) (p "cust" "mtr" z-0 mtr)
              (p "merc" "for-bank" z-2
                (enc n cost account bank-conf ncb
                  (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
              (p "merc" "bank-conf-commit" z-2
                (hash n (hash ncb bank-conf)))
              (p "merc" "bank-conf-decommit" z-2 (hash ncb bank-conf))
              (p "merc" "cost" z-2 cost) (p "merc" "n" z-2 n)
              (p "merc" "ncm" z-2 ncm) (p "merc" "item" z-2 item)
              (p "merc" "merc-conf" z-2 merc-conf)
              (p "merc" "btr" z-2 btr) (p "merc" "mtr" z-2 mtr)
              (p "merc" "c" z-2 c) (p "merc" "m" z-2 m)
              (p "merc" "b" z-2 b) (prec z 1 z-2 2) (prec z-0 0 z-2 0)
              (prec z-2 1 z 0) (prec z-2 3 z-0 1) (prec z-2 4 z-0 2)
              (uniq-at mtr z-2 1)))
          (exists ((z-2 strd))
            (and (= mtr-1 mtr-0) (p "bank" z-2 2) (p "merc" z-1 5)
              (p "cust" "mtr" z-0 mtr-0)
              (p "bank" "merc-conf-decommit" z-2
                (hash ncm item merc-conf))
              (p "bank" "account" z-2 account)
              (p "bank" "cost" z-2 cost) (p "bank" "n" z-2 n)
              (p "bank" "ncb" z-2 ncb)
              (p "bank" "bank-conf" z-2 bank-conf)
              (p "bank" "btr" z-2 btr-0) (p "bank" "mtr" z-2 mtr-0)
              (p "bank" "c" z-2 c) (p "bank" "m" z-2 m)
              (p "bank" "b" z-2 b)
              (p "merc" "bank-conf-decommit" z-1 (hash ncb bank-conf))
              (p "merc" "btr" z-1 btr-0) (prec z-2 1 z-1 2)
              (prec z-1 1 z-2 0) (prec z-1 3 z-0 1) (prec z-1 4 z-0 2)
              (uniq-at btr-0 z-2 1)))
          (exists ((z-2 z-3 strd))
            (and (p "bank" z-2 2) (p "merc" z-3 5)
              (p "bank" "merc-conf-decommit" z-2
                (hash ncm item merc-conf))
              (p "bank" "account" z-2 account)
              (p "bank" "cost" z-2 cost) (p "bank" "n" z-2 n)
              (p "bank" "ncb" z-2 ncb)
              (p "bank" "bank-conf" z-2 bank-conf)
              (p "bank" "btr" z-2 btr-0) (p "bank" "mtr" z-2 mtr-1)
              (p "bank" "c" z-2 c) (p "bank" "m" z-2 m)
              (p "bank" "b" z-2 b)
              (p "merc" "for-bank" z-3
                (enc n cost account bank-conf ncb
                  (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
              (p "merc" "bank-conf-commit" z-3
                (hash n (hash ncb bank-conf)))
              (p "merc" "bank-conf-decommit" z-3 (hash ncb bank-conf))
              (p "merc" "cost" z-3 cost) (p "merc" "n" z-3 n)
              (p "merc" "ncm" z-3 ncm) (p "merc" "item" z-3 item)
              (p "merc" "merc-conf" z-3 merc-conf)
              (p "merc" "btr" z-3 btr-0) (p "merc" "mtr" z-3 mtr-1)
              (p "merc" "c" z-3 c) (p "merc" "m" z-3 m)
              (p "merc" "b" z-3 b) (prec z-0 0 z-3 0) (prec z-2 1 z-3 2)
              (prec z-3 1 z-2 0) (prec z-3 3 z-0 1) (prec z-3 4 z-0 2)
              (uniq-at mtr-1 z-3 1) (uniq-at btr-0 z-2 1)))))))
  (operation encryption-test (displaced 3 0 bank 2)
    (sign
      (bconf (hash c m b n cost (hash n (hash ncm item merc-conf)))
        btr-0 mtr-1) (privk "sig" b)) (1 1))
  (strand-map 0 1 2)
  (traces
    ((recv
       (enc
         (payreq c m b (hash cost n) (hash ncm item merc-conf) mtr
           (cat
             (sign
               (order c m b cost
                 (enc n cost account bank-conf ncb
                   (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
               (privk "sig" c))
             (enc n cost account bank-conf ncb
               (hash n (hash ncm item merc-conf)) (pubk "enc" b))))
         (pubk "enc" b)))
      (send
        (enc (hash ncb bank-conf)
          (sign
            (bconf
              (hash c m b n cost (hash n (hash ncm item merc-conf))) btr
              mtr) (privk "sig" b)) (pubk "enc" m))))
    ((send
       (enc n cost item merc-conf ncm (hash n (hash ncb bank-conf))
         (sign
           (order c m b cost
             (enc n cost account bank-conf ncb
               (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
           (privk "sig" c)) (pubk "enc" m)))
      (recv
        (sign
          (bconf (hash c m b n cost (hash n (hash ncm item merc-conf)))
            btr mtr) (privk "sig" b)))
      (recv
        (sign
          (mconf (hash c m b n item cost (hash n (hash ncb bank-conf)))
            btr mtr) (privk "sig" m))))
    ((recv
       (enc n cost item merc-conf ncm (hash n (hash ncb bank-conf))
         (sign
           (order c m b cost
             (enc n cost account bank-conf ncb
               (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
           (privk "sig" c)) (pubk "enc" m)))
      (send
        (enc
          (payreq c m b (hash cost n) (hash ncm item merc-conf) mtr-0
            (cat
              (sign
                (order c m b cost
                  (enc n cost account bank-conf ncb
                    (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
                (privk "sig" c))
              (enc n cost account bank-conf ncb
                (hash n (hash ncm item merc-conf)) (pubk "enc" b))))
          (pubk "enc" b)))))
  (label 23)
  (parent 22)
  (unrealized (1 1) (1 2))
  (maps
    ((0 1 2)
      ((account account) (cost cost) (n n) (ncb ncb) (ncm ncm)
        (item item) (bank-conf bank-conf) (btr btr) (mtr mtr)
        (merc-conf merc-conf) (mtr-0 mtr-0) (btr-0 btr) (mtr-1 mtr)
        (c c) (m m) (b b))))
  (origs (btr (0 1)) (ncb (1 0)) (n (1 0)) (ncm (1 0)) (mtr-0 (2 1)))
  (comment "2 in cohort - 2 not yet seen"))

(defskeleton minipay
  (vars (account account-0 acct) (cost amount) (n ncb ncm ncb-0 data)
    (item merchandise)
    (bank-conf btr mtr merc-conf mtr-0 btr-0 mtr-1 bank-conf-0 text)
    (c m b name))
  (defstrand bank 2 (merc-conf-decommit (hash ncm item merc-conf))
    (account account) (cost cost) (n n) (ncb ncb) (bank-conf bank-conf)
    (btr btr) (mtr mtr) (c c) (m m) (b b))
  (defstrand cust 3 (account account) (cost cost) (n n) (ncb ncb)
    (ncm ncm) (item item) (merc-conf merc-conf) (bank-conf bank-conf)
    (btr btr-0) (mtr mtr-1) (c c) (m m) (b b))
  (defstrand merc 2
    (for-bank
      (enc n cost account bank-conf ncb
        (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
    (bank-conf-commit (hash n (hash ncb bank-conf))) (cost cost) (n n)
    (ncm ncm) (item item) (merc-conf merc-conf) (mtr mtr-0) (c c) (m m)
    (b b))
  (defstrand bank 2 (merc-conf-decommit (hash ncm item merc-conf))
    (account account-0) (cost cost) (n n) (ncb ncb-0)
    (bank-conf bank-conf-0) (btr btr-0) (mtr mtr-1) (c c) (m m) (b b))
  (precedes ((1 0) (2 0)) ((1 0) (3 0)) ((2 1) (0 0)) ((3 1) (1 1)))
  (non-orig (privk "enc" m) (privk "sig" c) (privk "sig" m)
    (privk "sig" b))
  (uniq-orig n ncb ncm btr mtr-0 btr-0)
  (facts (neq ncm ncb) (neq n ncm) (neq n ncb))
  (goals
    (forall
      ((account acct) (cost amount) (n ncb ncm data) (item merchandise)
        (bank-conf btr mtr merc-conf mtr-0 btr-0 mtr-1 text)
        (c m b name) (z z-0 z-1 strd))
      (implies
        (and (p "bank" z 2) (p "cust" z-0 3) (p "merc" z-1 2)
          (p "bank" "merc-conf-decommit" z (hash ncm item merc-conf))
          (p "bank" "account" z account) (p "bank" "cost" z cost)
          (p "bank" "n" z n) (p "bank" "ncb" z ncb)
          (p "bank" "bank-conf" z bank-conf) (p "bank" "btr" z btr)
          (p "bank" "mtr" z mtr) (p "bank" "c" z c) (p "bank" "m" z m)
          (p "bank" "b" z b) (p "cust" "account" z-0 account)
          (p "cust" "cost" z-0 cost) (p "cust" "n" z-0 n)
          (p "cust" "ncb" z-0 ncb) (p "cust" "ncm" z-0 ncm)
          (p "cust" "item" z-0 item)
          (p "cust" "merc-conf" z-0 merc-conf)
          (p "cust" "bank-conf" z-0 bank-conf)
          (p "cust" "btr" z-0 btr-0) (p "cust" "mtr" z-0 mtr-1)
          (p "cust" "c" z-0 c) (p "cust" "m" z-0 m) (p "cust" "b" z-0 b)
          (p "merc" "for-bank" z-1
            (enc n cost account bank-conf ncb
              (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
          (p "merc" "bank-conf-commit" z-1
            (hash n (hash ncb bank-conf))) (p "merc" "cost" z-1 cost)
          (p "merc" "n" z-1 n) (p "merc" "ncm" z-1 ncm)
          (p "merc" "item" z-1 item)
          (p "merc" "merc-conf" z-1 merc-conf)
          (p "merc" "mtr" z-1 mtr-0) (p "merc" "c" z-1 c)
          (p "merc" "m" z-1 m) (p "merc" "b" z-1 b) (prec z-0 0 z-1 0)
          (prec z-1 1 z 0) (non (privk "enc" m)) (non (privk "sig" c))
          (non (privk "sig" m)) (non (privk "sig" b)) (uniq-at btr z 1)
          (uniq-at mtr-0 z-1 1) (uniq-at ncm z-0 0) (uniq-at n z-0 0)
          (uniq-at ncb z-0 0) (fact neq n ncb) (fact neq n ncm)
          (fact neq ncm ncb))
        (or
          (and (= mtr-0 mtr) (= btr-0 btr) (= mtr-1 mtr)
            (p "merc" z-1 5) (p "cust" "btr" z-0 btr)
            (p "cust" "mtr" z-0 mtr)
            (p "merc" "bank-conf-decommit" z-1 (hash ncb bank-conf))
            (p "merc" "btr" z-1 btr) (p "merc" "mtr" z-1 mtr)
            (prec z 1 z-1 2) (prec z-1 3 z-0 1) (prec z-1 4 z-0 2)
            (uniq-at mtr z-1 1))
          (exists ((z-2 strd))
            (and (= btr-0 btr) (= mtr-1 mtr) (p "merc" z-2 5)
              (p "cust" "btr" z-0 btr) (p "cust" "mtr" z-0 mtr)
              (p "merc" "for-bank" z-2
                (enc n cost account bank-conf ncb
                  (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
              (p "merc" "bank-conf-commit" z-2
                (hash n (hash ncb bank-conf)))
              (p "merc" "bank-conf-decommit" z-2 (hash ncb bank-conf))
              (p "merc" "cost" z-2 cost) (p "merc" "n" z-2 n)
              (p "merc" "ncm" z-2 ncm) (p "merc" "item" z-2 item)
              (p "merc" "merc-conf" z-2 merc-conf)
              (p "merc" "btr" z-2 btr) (p "merc" "mtr" z-2 mtr)
              (p "merc" "c" z-2 c) (p "merc" "m" z-2 m)
              (p "merc" "b" z-2 b) (prec z 1 z-2 2) (prec z-0 0 z-2 0)
              (prec z-2 1 z 0) (prec z-2 3 z-0 1) (prec z-2 4 z-0 2)
              (uniq-at mtr z-2 1)))
          (exists ((z-2 strd))
            (and (= mtr-1 mtr-0) (p "bank" z-2 2) (p "merc" z-1 5)
              (p "cust" "mtr" z-0 mtr-0)
              (p "bank" "merc-conf-decommit" z-2
                (hash ncm item merc-conf))
              (p "bank" "account" z-2 account)
              (p "bank" "cost" z-2 cost) (p "bank" "n" z-2 n)
              (p "bank" "ncb" z-2 ncb)
              (p "bank" "bank-conf" z-2 bank-conf)
              (p "bank" "btr" z-2 btr-0) (p "bank" "mtr" z-2 mtr-0)
              (p "bank" "c" z-2 c) (p "bank" "m" z-2 m)
              (p "bank" "b" z-2 b)
              (p "merc" "bank-conf-decommit" z-1 (hash ncb bank-conf))
              (p "merc" "btr" z-1 btr-0) (prec z-2 1 z-1 2)
              (prec z-1 1 z-2 0) (prec z-1 3 z-0 1) (prec z-1 4 z-0 2)
              (uniq-at btr-0 z-2 1)))
          (exists ((z-2 z-3 strd))
            (and (p "bank" z-2 2) (p "merc" z-3 5)
              (p "bank" "merc-conf-decommit" z-2
                (hash ncm item merc-conf))
              (p "bank" "account" z-2 account)
              (p "bank" "cost" z-2 cost) (p "bank" "n" z-2 n)
              (p "bank" "ncb" z-2 ncb)
              (p "bank" "bank-conf" z-2 bank-conf)
              (p "bank" "btr" z-2 btr-0) (p "bank" "mtr" z-2 mtr-1)
              (p "bank" "c" z-2 c) (p "bank" "m" z-2 m)
              (p "bank" "b" z-2 b)
              (p "merc" "for-bank" z-3
                (enc n cost account bank-conf ncb
                  (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
              (p "merc" "bank-conf-commit" z-3
                (hash n (hash ncb bank-conf)))
              (p "merc" "bank-conf-decommit" z-3 (hash ncb bank-conf))
              (p "merc" "cost" z-3 cost) (p "merc" "n" z-3 n)
              (p "merc" "ncm" z-3 ncm) (p "merc" "item" z-3 item)
              (p "merc" "merc-conf" z-3 merc-conf)
              (p "merc" "btr" z-3 btr-0) (p "merc" "mtr" z-3 mtr-1)
              (p "merc" "c" z-3 c) (p "merc" "m" z-3 m)
              (p "merc" "b" z-3 b) (prec z-0 0 z-3 0) (prec z-2 1 z-3 2)
              (prec z-3 1 z-2 0) (prec z-3 3 z-0 1) (prec z-3 4 z-0 2)
              (uniq-at mtr-1 z-3 1) (uniq-at btr-0 z-2 1)))))))
  (operation encryption-test (added-strand bank 2)
    (sign
      (bconf (hash c m b n cost (hash n (hash ncm item merc-conf)))
        btr-0 mtr-1) (privk "sig" b)) (1 1))
  (strand-map 0 1 2)
  (traces
    ((recv
       (enc
         (payreq c m b (hash cost n) (hash ncm item merc-conf) mtr
           (cat
             (sign
               (order c m b cost
                 (enc n cost account bank-conf ncb
                   (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
               (privk "sig" c))
             (enc n cost account bank-conf ncb
               (hash n (hash ncm item merc-conf)) (pubk "enc" b))))
         (pubk "enc" b)))
      (send
        (enc (hash ncb bank-conf)
          (sign
            (bconf
              (hash c m b n cost (hash n (hash ncm item merc-conf))) btr
              mtr) (privk "sig" b)) (pubk "enc" m))))
    ((send
       (enc n cost item merc-conf ncm (hash n (hash ncb bank-conf))
         (sign
           (order c m b cost
             (enc n cost account bank-conf ncb
               (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
           (privk "sig" c)) (pubk "enc" m)))
      (recv
        (sign
          (bconf (hash c m b n cost (hash n (hash ncm item merc-conf)))
            btr-0 mtr-1) (privk "sig" b)))
      (recv
        (sign
          (mconf (hash c m b n item cost (hash n (hash ncb bank-conf)))
            btr-0 mtr-1) (privk "sig" m))))
    ((recv
       (enc n cost item merc-conf ncm (hash n (hash ncb bank-conf))
         (sign
           (order c m b cost
             (enc n cost account bank-conf ncb
               (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
           (privk "sig" c)) (pubk "enc" m)))
      (send
        (enc
          (payreq c m b (hash cost n) (hash ncm item merc-conf) mtr-0
            (cat
              (sign
                (order c m b cost
                  (enc n cost account bank-conf ncb
                    (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
                (privk "sig" c))
              (enc n cost account bank-conf ncb
                (hash n (hash ncm item merc-conf)) (pubk "enc" b))))
          (pubk "enc" b))))
    ((recv
       (enc
         (payreq c m b (hash cost n) (hash ncm item merc-conf) mtr-1
           (cat
             (sign
               (order c m b cost
                 (enc n cost account-0 bank-conf-0 ncb-0
                   (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
               (privk "sig" c))
             (enc n cost account-0 bank-conf-0 ncb-0
               (hash n (hash ncm item merc-conf)) (pubk "enc" b))))
         (pubk "enc" b)))
      (send
        (enc (hash ncb-0 bank-conf-0)
          (sign
            (bconf
              (hash c m b n cost (hash n (hash ncm item merc-conf)))
              btr-0 mtr-1) (privk "sig" b)) (pubk "enc" m)))))
  (label 24)
  (parent 22)
  (unrealized (1 1) (1 2) (3 0))
  (maps
    ((0 1 2)
      ((account account) (cost cost) (n n) (ncb ncb) (ncm ncm)
        (item item) (bank-conf bank-conf) (btr btr) (mtr mtr)
        (merc-conf merc-conf) (mtr-0 mtr-0) (btr-0 btr-0) (mtr-1 mtr-1)
        (c c) (m m) (b b))))
  (comment "2 in cohort - 2 not yet seen"))

(defskeleton minipay
  (vars (account acct) (cost amount) (n ncb ncm data) (item merchandise)
    (bank-conf btr mtr merc-conf text) (c m b name))
  (defstrand bank 2 (merc-conf-decommit (hash ncm item merc-conf))
    (account account) (cost cost) (n n) (ncb ncb) (bank-conf bank-conf)
    (btr btr) (mtr mtr) (c c) (m m) (b b))
  (defstrand cust 3 (account account) (cost cost) (n n) (ncb ncb)
    (ncm ncm) (item item) (merc-conf merc-conf) (bank-conf bank-conf)
    (btr btr) (mtr mtr) (c c) (m m) (b b))
  (defstrand merc 4
    (for-bank
      (enc n cost account bank-conf ncb
        (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
    (bank-conf-commit (hash n (hash ncb bank-conf)))
    (bank-conf-decommit (hash ncb bank-conf)) (cost cost) (n n)
    (ncm ncm) (item item) (merc-conf merc-conf) (btr btr) (mtr mtr)
    (c c) (m m) (b b))
  (precedes ((0 1) (2 2)) ((1 0) (2 0)) ((2 1) (0 0)) ((2 3) (1 1)))
  (non-orig (privk "enc" m) (privk "sig" c) (privk "sig" m)
    (privk "sig" b))
  (uniq-orig n ncb ncm btr mtr)
  (facts (neq ncm ncb) (neq n ncm) (neq n ncb))
  (goals
    (forall
      ((account acct) (cost amount) (n ncb ncm data) (item merchandise)
        (bank-conf btr mtr merc-conf mtr-0 btr-0 mtr-1 text)
        (c m b name) (z z-0 z-1 strd))
      (implies
        (and (p "bank" z 2) (p "cust" z-0 3) (p "merc" z-1 2)
          (p "bank" "merc-conf-decommit" z (hash ncm item merc-conf))
          (p "bank" "account" z account) (p "bank" "cost" z cost)
          (p "bank" "n" z n) (p "bank" "ncb" z ncb)
          (p "bank" "bank-conf" z bank-conf) (p "bank" "btr" z btr)
          (p "bank" "mtr" z mtr) (p "bank" "c" z c) (p "bank" "m" z m)
          (p "bank" "b" z b) (p "cust" "account" z-0 account)
          (p "cust" "cost" z-0 cost) (p "cust" "n" z-0 n)
          (p "cust" "ncb" z-0 ncb) (p "cust" "ncm" z-0 ncm)
          (p "cust" "item" z-0 item)
          (p "cust" "merc-conf" z-0 merc-conf)
          (p "cust" "bank-conf" z-0 bank-conf)
          (p "cust" "btr" z-0 btr-0) (p "cust" "mtr" z-0 mtr-1)
          (p "cust" "c" z-0 c) (p "cust" "m" z-0 m) (p "cust" "b" z-0 b)
          (p "merc" "for-bank" z-1
            (enc n cost account bank-conf ncb
              (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
          (p "merc" "bank-conf-commit" z-1
            (hash n (hash ncb bank-conf))) (p "merc" "cost" z-1 cost)
          (p "merc" "n" z-1 n) (p "merc" "ncm" z-1 ncm)
          (p "merc" "item" z-1 item)
          (p "merc" "merc-conf" z-1 merc-conf)
          (p "merc" "mtr" z-1 mtr-0) (p "merc" "c" z-1 c)
          (p "merc" "m" z-1 m) (p "merc" "b" z-1 b) (prec z-0 0 z-1 0)
          (prec z-1 1 z 0) (non (privk "enc" m)) (non (privk "sig" c))
          (non (privk "sig" m)) (non (privk "sig" b)) (uniq-at btr z 1)
          (uniq-at mtr-0 z-1 1) (uniq-at ncm z-0 0) (uniq-at n z-0 0)
          (uniq-at ncb z-0 0) (fact neq n ncb) (fact neq n ncm)
          (fact neq ncm ncb))
        (or
          (and (= mtr-0 mtr) (= btr-0 btr) (= mtr-1 mtr)
            (p "merc" z-1 5) (p "cust" "btr" z-0 btr)
            (p "cust" "mtr" z-0 mtr)
            (p "merc" "bank-conf-decommit" z-1 (hash ncb bank-conf))
            (p "merc" "btr" z-1 btr) (p "merc" "mtr" z-1 mtr)
            (prec z 1 z-1 2) (prec z-1 3 z-0 1) (prec z-1 4 z-0 2)
            (uniq-at mtr z-1 1))
          (exists ((z-2 strd))
            (and (= btr-0 btr) (= mtr-1 mtr) (p "merc" z-2 5)
              (p "cust" "btr" z-0 btr) (p "cust" "mtr" z-0 mtr)
              (p "merc" "for-bank" z-2
                (enc n cost account bank-conf ncb
                  (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
              (p "merc" "bank-conf-commit" z-2
                (hash n (hash ncb bank-conf)))
              (p "merc" "bank-conf-decommit" z-2 (hash ncb bank-conf))
              (p "merc" "cost" z-2 cost) (p "merc" "n" z-2 n)
              (p "merc" "ncm" z-2 ncm) (p "merc" "item" z-2 item)
              (p "merc" "merc-conf" z-2 merc-conf)
              (p "merc" "btr" z-2 btr) (p "merc" "mtr" z-2 mtr)
              (p "merc" "c" z-2 c) (p "merc" "m" z-2 m)
              (p "merc" "b" z-2 b) (prec z 1 z-2 2) (prec z-0 0 z-2 0)
              (prec z-2 1 z 0) (prec z-2 3 z-0 1) (prec z-2 4 z-0 2)
              (uniq-at mtr z-2 1)))
          (exists ((z-2 strd))
            (and (= mtr-1 mtr-0) (p "bank" z-2 2) (p "merc" z-1 5)
              (p "cust" "mtr" z-0 mtr-0)
              (p "bank" "merc-conf-decommit" z-2
                (hash ncm item merc-conf))
              (p "bank" "account" z-2 account)
              (p "bank" "cost" z-2 cost) (p "bank" "n" z-2 n)
              (p "bank" "ncb" z-2 ncb)
              (p "bank" "bank-conf" z-2 bank-conf)
              (p "bank" "btr" z-2 btr-0) (p "bank" "mtr" z-2 mtr-0)
              (p "bank" "c" z-2 c) (p "bank" "m" z-2 m)
              (p "bank" "b" z-2 b)
              (p "merc" "bank-conf-decommit" z-1 (hash ncb bank-conf))
              (p "merc" "btr" z-1 btr-0) (prec z-2 1 z-1 2)
              (prec z-1 1 z-2 0) (prec z-1 3 z-0 1) (prec z-1 4 z-0 2)
              (uniq-at btr-0 z-2 1)))
          (exists ((z-2 z-3 strd))
            (and (p "bank" z-2 2) (p "merc" z-3 5)
              (p "bank" "merc-conf-decommit" z-2
                (hash ncm item merc-conf))
              (p "bank" "account" z-2 account)
              (p "bank" "cost" z-2 cost) (p "bank" "n" z-2 n)
              (p "bank" "ncb" z-2 ncb)
              (p "bank" "bank-conf" z-2 bank-conf)
              (p "bank" "btr" z-2 btr-0) (p "bank" "mtr" z-2 mtr-1)
              (p "bank" "c" z-2 c) (p "bank" "m" z-2 m)
              (p "bank" "b" z-2 b)
              (p "merc" "for-bank" z-3
                (enc n cost account bank-conf ncb
                  (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
              (p "merc" "bank-conf-commit" z-3
                (hash n (hash ncb bank-conf)))
              (p "merc" "bank-conf-decommit" z-3 (hash ncb bank-conf))
              (p "merc" "cost" z-3 cost) (p "merc" "n" z-3 n)
              (p "merc" "ncm" z-3 ncm) (p "merc" "item" z-3 item)
              (p "merc" "merc-conf" z-3 merc-conf)
              (p "merc" "btr" z-3 btr-0) (p "merc" "mtr" z-3 mtr-1)
              (p "merc" "c" z-3 c) (p "merc" "m" z-3 m)
              (p "merc" "b" z-3 b) (prec z-0 0 z-3 0) (prec z-2 1 z-3 2)
              (prec z-3 1 z-2 0) (prec z-3 3 z-0 1) (prec z-3 4 z-0 2)
              (uniq-at mtr-1 z-3 1) (uniq-at btr-0 z-2 1)))))))
  (operation nonce-test (displaced 2 3 merc 4) btr (1 1)
    (enc (hash ncb bank-conf)
      (sign
        (bconf (hash c m b n cost (hash n (hash ncm item merc-conf)))
          btr mtr) (privk "sig" b)) (pubk "enc" m)))
  (strand-map 0 1 2)
  (traces
    ((recv
       (enc
         (payreq c m b (hash cost n) (hash ncm item merc-conf) mtr
           (cat
             (sign
               (order c m b cost
                 (enc n cost account bank-conf ncb
                   (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
               (privk "sig" c))
             (enc n cost account bank-conf ncb
               (hash n (hash ncm item merc-conf)) (pubk "enc" b))))
         (pubk "enc" b)))
      (send
        (enc (hash ncb bank-conf)
          (sign
            (bconf
              (hash c m b n cost (hash n (hash ncm item merc-conf))) btr
              mtr) (privk "sig" b)) (pubk "enc" m))))
    ((send
       (enc n cost item merc-conf ncm (hash n (hash ncb bank-conf))
         (sign
           (order c m b cost
             (enc n cost account bank-conf ncb
               (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
           (privk "sig" c)) (pubk "enc" m)))
      (recv
        (sign
          (bconf (hash c m b n cost (hash n (hash ncm item merc-conf)))
            btr mtr) (privk "sig" b)))
      (recv
        (sign
          (mconf (hash c m b n item cost (hash n (hash ncb bank-conf)))
            btr mtr) (privk "sig" m))))
    ((recv
       (enc n cost item merc-conf ncm (hash n (hash ncb bank-conf))
         (sign
           (order c m b cost
             (enc n cost account bank-conf ncb
               (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
           (privk "sig" c)) (pubk "enc" m)))
      (send
        (enc
          (payreq c m b (hash cost n) (hash ncm item merc-conf) mtr
            (cat
              (sign
                (order c m b cost
                  (enc n cost account bank-conf ncb
                    (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
                (privk "sig" c))
              (enc n cost account bank-conf ncb
                (hash n (hash ncm item merc-conf)) (pubk "enc" b))))
          (pubk "enc" b)))
      (recv
        (enc (hash ncb bank-conf)
          (sign
            (bconf
              (hash c m b n cost (hash n (hash ncm item merc-conf))) btr
              mtr) (privk "sig" b)) (pubk "enc" m)))
      (send
        (sign
          (bconf (hash c m b n cost (hash n (hash ncm item merc-conf)))
            btr mtr) (privk "sig" b)))))
  (label 25)
  (parent 23)
  (unrealized (1 2))
  (maps
    ((0 1 2)
      ((account account) (cost cost) (n n) (ncb ncb) (ncm ncm)
        (item item) (bank-conf bank-conf) (btr btr) (mtr mtr)
        (merc-conf merc-conf) (mtr-0 mtr) (btr-0 btr) (mtr-1 mtr) (c c)
        (m m) (b b))))
  (origs (mtr (2 1)) (btr (0 1)) (ncb (1 0)) (n (1 0)) (ncm (1 0)))
  (comment "1 in cohort - 1 not yet seen"))

(defskeleton minipay
  (vars (for-bank mesg) (account acct) (cost amount) (n ncb ncm data)
    (item merchandise) (bank-conf btr mtr merc-conf mtr-0 text)
    (c m b name))
  (defstrand bank 2 (merc-conf-decommit (hash ncm item merc-conf))
    (account account) (cost cost) (n n) (ncb ncb) (bank-conf bank-conf)
    (btr btr) (mtr mtr) (c c) (m m) (b b))
  (defstrand cust 3 (account account) (cost cost) (n n) (ncb ncb)
    (ncm ncm) (item item) (merc-conf merc-conf) (bank-conf bank-conf)
    (btr btr) (mtr mtr) (c c) (m m) (b b))
  (defstrand merc 2
    (for-bank
      (enc n cost account bank-conf ncb
        (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
    (bank-conf-commit (hash n (hash ncb bank-conf))) (cost cost) (n n)
    (ncm ncm) (item item) (merc-conf merc-conf) (mtr mtr-0) (c c) (m m)
    (b b))
  (defstrand merc 4 (for-bank for-bank)
    (bank-conf-commit (hash n (hash ncb bank-conf)))
    (bank-conf-decommit (hash ncb bank-conf)) (cost cost) (n n)
    (ncm ncm) (item item) (merc-conf merc-conf) (btr btr) (mtr mtr)
    (c c) (m m) (b b))
  (precedes ((0 1) (3 2)) ((1 0) (2 0)) ((1 0) (3 0)) ((2 1) (0 0))
    ((3 1) (0 0)) ((3 3) (1 1)))
  (non-orig (privk "enc" m) (privk "sig" c) (privk "sig" m)
    (privk "sig" b))
  (uniq-orig n ncb ncm btr mtr mtr-0)
  (facts (neq ncm ncb) (neq n ncm) (neq n ncb))
  (goals
    (forall
      ((account acct) (cost amount) (n ncb ncm data) (item merchandise)
        (bank-conf btr mtr merc-conf mtr-0 btr-0 mtr-1 text)
        (c m b name) (z z-0 z-1 strd))
      (implies
        (and (p "bank" z 2) (p "cust" z-0 3) (p "merc" z-1 2)
          (p "bank" "merc-conf-decommit" z (hash ncm item merc-conf))
          (p "bank" "account" z account) (p "bank" "cost" z cost)
          (p "bank" "n" z n) (p "bank" "ncb" z ncb)
          (p "bank" "bank-conf" z bank-conf) (p "bank" "btr" z btr)
          (p "bank" "mtr" z mtr) (p "bank" "c" z c) (p "bank" "m" z m)
          (p "bank" "b" z b) (p "cust" "account" z-0 account)
          (p "cust" "cost" z-0 cost) (p "cust" "n" z-0 n)
          (p "cust" "ncb" z-0 ncb) (p "cust" "ncm" z-0 ncm)
          (p "cust" "item" z-0 item)
          (p "cust" "merc-conf" z-0 merc-conf)
          (p "cust" "bank-conf" z-0 bank-conf)
          (p "cust" "btr" z-0 btr-0) (p "cust" "mtr" z-0 mtr-1)
          (p "cust" "c" z-0 c) (p "cust" "m" z-0 m) (p "cust" "b" z-0 b)
          (p "merc" "for-bank" z-1
            (enc n cost account bank-conf ncb
              (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
          (p "merc" "bank-conf-commit" z-1
            (hash n (hash ncb bank-conf))) (p "merc" "cost" z-1 cost)
          (p "merc" "n" z-1 n) (p "merc" "ncm" z-1 ncm)
          (p "merc" "item" z-1 item)
          (p "merc" "merc-conf" z-1 merc-conf)
          (p "merc" "mtr" z-1 mtr-0) (p "merc" "c" z-1 c)
          (p "merc" "m" z-1 m) (p "merc" "b" z-1 b) (prec z-0 0 z-1 0)
          (prec z-1 1 z 0) (non (privk "enc" m)) (non (privk "sig" c))
          (non (privk "sig" m)) (non (privk "sig" b)) (uniq-at btr z 1)
          (uniq-at mtr-0 z-1 1) (uniq-at ncm z-0 0) (uniq-at n z-0 0)
          (uniq-at ncb z-0 0) (fact neq n ncb) (fact neq n ncm)
          (fact neq ncm ncb))
        (or
          (and (= mtr-0 mtr) (= btr-0 btr) (= mtr-1 mtr)
            (p "merc" z-1 5) (p "cust" "btr" z-0 btr)
            (p "cust" "mtr" z-0 mtr)
            (p "merc" "bank-conf-decommit" z-1 (hash ncb bank-conf))
            (p "merc" "btr" z-1 btr) (p "merc" "mtr" z-1 mtr)
            (prec z 1 z-1 2) (prec z-1 3 z-0 1) (prec z-1 4 z-0 2)
            (uniq-at mtr z-1 1))
          (exists ((z-2 strd))
            (and (= btr-0 btr) (= mtr-1 mtr) (p "merc" z-2 5)
              (p "cust" "btr" z-0 btr) (p "cust" "mtr" z-0 mtr)
              (p "merc" "for-bank" z-2
                (enc n cost account bank-conf ncb
                  (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
              (p "merc" "bank-conf-commit" z-2
                (hash n (hash ncb bank-conf)))
              (p "merc" "bank-conf-decommit" z-2 (hash ncb bank-conf))
              (p "merc" "cost" z-2 cost) (p "merc" "n" z-2 n)
              (p "merc" "ncm" z-2 ncm) (p "merc" "item" z-2 item)
              (p "merc" "merc-conf" z-2 merc-conf)
              (p "merc" "btr" z-2 btr) (p "merc" "mtr" z-2 mtr)
              (p "merc" "c" z-2 c) (p "merc" "m" z-2 m)
              (p "merc" "b" z-2 b) (prec z 1 z-2 2) (prec z-0 0 z-2 0)
              (prec z-2 1 z 0) (prec z-2 3 z-0 1) (prec z-2 4 z-0 2)
              (uniq-at mtr z-2 1)))
          (exists ((z-2 strd))
            (and (= mtr-1 mtr-0) (p "bank" z-2 2) (p "merc" z-1 5)
              (p "cust" "mtr" z-0 mtr-0)
              (p "bank" "merc-conf-decommit" z-2
                (hash ncm item merc-conf))
              (p "bank" "account" z-2 account)
              (p "bank" "cost" z-2 cost) (p "bank" "n" z-2 n)
              (p "bank" "ncb" z-2 ncb)
              (p "bank" "bank-conf" z-2 bank-conf)
              (p "bank" "btr" z-2 btr-0) (p "bank" "mtr" z-2 mtr-0)
              (p "bank" "c" z-2 c) (p "bank" "m" z-2 m)
              (p "bank" "b" z-2 b)
              (p "merc" "bank-conf-decommit" z-1 (hash ncb bank-conf))
              (p "merc" "btr" z-1 btr-0) (prec z-2 1 z-1 2)
              (prec z-1 1 z-2 0) (prec z-1 3 z-0 1) (prec z-1 4 z-0 2)
              (uniq-at btr-0 z-2 1)))
          (exists ((z-2 z-3 strd))
            (and (p "bank" z-2 2) (p "merc" z-3 5)
              (p "bank" "merc-conf-decommit" z-2
                (hash ncm item merc-conf))
              (p "bank" "account" z-2 account)
              (p "bank" "cost" z-2 cost) (p "bank" "n" z-2 n)
              (p "bank" "ncb" z-2 ncb)
              (p "bank" "bank-conf" z-2 bank-conf)
              (p "bank" "btr" z-2 btr-0) (p "bank" "mtr" z-2 mtr-1)
              (p "bank" "c" z-2 c) (p "bank" "m" z-2 m)
              (p "bank" "b" z-2 b)
              (p "merc" "for-bank" z-3
                (enc n cost account bank-conf ncb
                  (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
              (p "merc" "bank-conf-commit" z-3
                (hash n (hash ncb bank-conf)))
              (p "merc" "bank-conf-decommit" z-3 (hash ncb bank-conf))
              (p "merc" "cost" z-3 cost) (p "merc" "n" z-3 n)
              (p "merc" "ncm" z-3 ncm) (p "merc" "item" z-3 item)
              (p "merc" "merc-conf" z-3 merc-conf)
              (p "merc" "btr" z-3 btr-0) (p "merc" "mtr" z-3 mtr-1)
              (p "merc" "c" z-3 c) (p "merc" "m" z-3 m)
              (p "merc" "b" z-3 b) (prec z-0 0 z-3 0) (prec z-2 1 z-3 2)
              (prec z-3 1 z-2 0) (prec z-3 3 z-0 1) (prec z-3 4 z-0 2)
              (uniq-at mtr-1 z-3 1) (uniq-at btr-0 z-2 1)))))))
  (rule cheq-merc-4)
  (operation nonce-test (added-strand merc 4) btr (1 1)
    (enc (hash ncb bank-conf)
      (sign
        (bconf (hash c m b n cost (hash n (hash ncm item merc-conf)))
          btr mtr) (privk "sig" b)) (pubk "enc" m)))
  (strand-map 0 1 2)
  (traces
    ((recv
       (enc
         (payreq c m b (hash cost n) (hash ncm item merc-conf) mtr
           (cat
             (sign
               (order c m b cost
                 (enc n cost account bank-conf ncb
                   (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
               (privk "sig" c))
             (enc n cost account bank-conf ncb
               (hash n (hash ncm item merc-conf)) (pubk "enc" b))))
         (pubk "enc" b)))
      (send
        (enc (hash ncb bank-conf)
          (sign
            (bconf
              (hash c m b n cost (hash n (hash ncm item merc-conf))) btr
              mtr) (privk "sig" b)) (pubk "enc" m))))
    ((send
       (enc n cost item merc-conf ncm (hash n (hash ncb bank-conf))
         (sign
           (order c m b cost
             (enc n cost account bank-conf ncb
               (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
           (privk "sig" c)) (pubk "enc" m)))
      (recv
        (sign
          (bconf (hash c m b n cost (hash n (hash ncm item merc-conf)))
            btr mtr) (privk "sig" b)))
      (recv
        (sign
          (mconf (hash c m b n item cost (hash n (hash ncb bank-conf)))
            btr mtr) (privk "sig" m))))
    ((recv
       (enc n cost item merc-conf ncm (hash n (hash ncb bank-conf))
         (sign
           (order c m b cost
             (enc n cost account bank-conf ncb
               (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
           (privk "sig" c)) (pubk "enc" m)))
      (send
        (enc
          (payreq c m b (hash cost n) (hash ncm item merc-conf) mtr-0
            (cat
              (sign
                (order c m b cost
                  (enc n cost account bank-conf ncb
                    (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
                (privk "sig" c))
              (enc n cost account bank-conf ncb
                (hash n (hash ncm item merc-conf)) (pubk "enc" b))))
          (pubk "enc" b))))
    ((recv
       (enc n cost item merc-conf ncm (hash n (hash ncb bank-conf))
         (sign (order c m b cost for-bank) (privk "sig" c))
         (pubk "enc" m)))
      (send
        (enc
          (payreq c m b (hash cost n) (hash ncm item merc-conf) mtr
            (cat (sign (order c m b cost for-bank) (privk "sig" c))
              for-bank)) (pubk "enc" b)))
      (recv
        (enc (hash ncb bank-conf)
          (sign
            (bconf
              (hash c m b n cost (hash n (hash ncm item merc-conf))) btr
              mtr) (privk "sig" b)) (pubk "enc" m)))
      (send
        (sign
          (bconf (hash c m b n cost (hash n (hash ncm item merc-conf)))
            btr mtr) (privk "sig" b)))))
  (label 26)
  (parent 23)
  (unrealized (1 2) (3 0))
  (maps
    ((0 1 2)
      ((account account) (cost cost) (n n) (ncb ncb) (ncm ncm)
        (item item) (bank-conf bank-conf) (btr btr) (mtr mtr)
        (merc-conf merc-conf) (mtr-0 mtr-0) (btr-0 btr) (mtr-1 mtr)
        (c c) (m m) (b b))))
  (comment "1 in cohort - 1 not yet seen"))

(defskeleton minipay
  (vars (account account-0 acct) (cost amount) (n ncb ncm ncb-0 data)
    (item merchandise)
    (bank-conf btr mtr merc-conf mtr-0 btr-0 mtr-1 bank-conf-0 text)
    (c m b name))
  (defstrand bank 2 (merc-conf-decommit (hash ncm item merc-conf))
    (account account) (cost cost) (n n) (ncb ncb) (bank-conf bank-conf)
    (btr btr) (mtr mtr) (c c) (m m) (b b))
  (defstrand cust 3 (account account) (cost cost) (n n) (ncb ncb)
    (ncm ncm) (item item) (merc-conf merc-conf) (bank-conf bank-conf)
    (btr btr-0) (mtr mtr-1) (c c) (m m) (b b))
  (defstrand merc 2
    (for-bank
      (enc n cost account bank-conf ncb
        (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
    (bank-conf-commit (hash n (hash ncb bank-conf))) (cost cost) (n n)
    (ncm ncm) (item item) (merc-conf merc-conf) (mtr mtr-0) (c c) (m m)
    (b b))
  (defstrand bank 2 (merc-conf-decommit (hash ncm item merc-conf))
    (account account-0) (cost cost) (n n) (ncb ncb-0)
    (bank-conf bank-conf-0) (btr btr-0) (mtr mtr-1) (c c) (m m) (b b))
  (precedes ((1 0) (2 0)) ((2 1) (0 0)) ((2 1) (3 0)) ((3 1) (1 1)))
  (non-orig (privk "enc" m) (privk "sig" c) (privk "sig" m)
    (privk "sig" b))
  (uniq-orig n ncb ncm btr mtr-0 btr-0)
  (facts (neq ncm ncb) (neq n ncm) (neq n ncb))
  (goals
    (forall
      ((account acct) (cost amount) (n ncb ncm data) (item merchandise)
        (bank-conf btr mtr merc-conf mtr-0 btr-0 mtr-1 text)
        (c m b name) (z z-0 z-1 strd))
      (implies
        (and (p "bank" z 2) (p "cust" z-0 3) (p "merc" z-1 2)
          (p "bank" "merc-conf-decommit" z (hash ncm item merc-conf))
          (p "bank" "account" z account) (p "bank" "cost" z cost)
          (p "bank" "n" z n) (p "bank" "ncb" z ncb)
          (p "bank" "bank-conf" z bank-conf) (p "bank" "btr" z btr)
          (p "bank" "mtr" z mtr) (p "bank" "c" z c) (p "bank" "m" z m)
          (p "bank" "b" z b) (p "cust" "account" z-0 account)
          (p "cust" "cost" z-0 cost) (p "cust" "n" z-0 n)
          (p "cust" "ncb" z-0 ncb) (p "cust" "ncm" z-0 ncm)
          (p "cust" "item" z-0 item)
          (p "cust" "merc-conf" z-0 merc-conf)
          (p "cust" "bank-conf" z-0 bank-conf)
          (p "cust" "btr" z-0 btr-0) (p "cust" "mtr" z-0 mtr-1)
          (p "cust" "c" z-0 c) (p "cust" "m" z-0 m) (p "cust" "b" z-0 b)
          (p "merc" "for-bank" z-1
            (enc n cost account bank-conf ncb
              (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
          (p "merc" "bank-conf-commit" z-1
            (hash n (hash ncb bank-conf))) (p "merc" "cost" z-1 cost)
          (p "merc" "n" z-1 n) (p "merc" "ncm" z-1 ncm)
          (p "merc" "item" z-1 item)
          (p "merc" "merc-conf" z-1 merc-conf)
          (p "merc" "mtr" z-1 mtr-0) (p "merc" "c" z-1 c)
          (p "merc" "m" z-1 m) (p "merc" "b" z-1 b) (prec z-0 0 z-1 0)
          (prec z-1 1 z 0) (non (privk "enc" m)) (non (privk "sig" c))
          (non (privk "sig" m)) (non (privk "sig" b)) (uniq-at btr z 1)
          (uniq-at mtr-0 z-1 1) (uniq-at ncm z-0 0) (uniq-at n z-0 0)
          (uniq-at ncb z-0 0) (fact neq n ncb) (fact neq n ncm)
          (fact neq ncm ncb))
        (or
          (and (= mtr-0 mtr) (= btr-0 btr) (= mtr-1 mtr)
            (p "merc" z-1 5) (p "cust" "btr" z-0 btr)
            (p "cust" "mtr" z-0 mtr)
            (p "merc" "bank-conf-decommit" z-1 (hash ncb bank-conf))
            (p "merc" "btr" z-1 btr) (p "merc" "mtr" z-1 mtr)
            (prec z 1 z-1 2) (prec z-1 3 z-0 1) (prec z-1 4 z-0 2)
            (uniq-at mtr z-1 1))
          (exists ((z-2 strd))
            (and (= btr-0 btr) (= mtr-1 mtr) (p "merc" z-2 5)
              (p "cust" "btr" z-0 btr) (p "cust" "mtr" z-0 mtr)
              (p "merc" "for-bank" z-2
                (enc n cost account bank-conf ncb
                  (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
              (p "merc" "bank-conf-commit" z-2
                (hash n (hash ncb bank-conf)))
              (p "merc" "bank-conf-decommit" z-2 (hash ncb bank-conf))
              (p "merc" "cost" z-2 cost) (p "merc" "n" z-2 n)
              (p "merc" "ncm" z-2 ncm) (p "merc" "item" z-2 item)
              (p "merc" "merc-conf" z-2 merc-conf)
              (p "merc" "btr" z-2 btr) (p "merc" "mtr" z-2 mtr)
              (p "merc" "c" z-2 c) (p "merc" "m" z-2 m)
              (p "merc" "b" z-2 b) (prec z 1 z-2 2) (prec z-0 0 z-2 0)
              (prec z-2 1 z 0) (prec z-2 3 z-0 1) (prec z-2 4 z-0 2)
              (uniq-at mtr z-2 1)))
          (exists ((z-2 strd))
            (and (= mtr-1 mtr-0) (p "bank" z-2 2) (p "merc" z-1 5)
              (p "cust" "mtr" z-0 mtr-0)
              (p "bank" "merc-conf-decommit" z-2
                (hash ncm item merc-conf))
              (p "bank" "account" z-2 account)
              (p "bank" "cost" z-2 cost) (p "bank" "n" z-2 n)
              (p "bank" "ncb" z-2 ncb)
              (p "bank" "bank-conf" z-2 bank-conf)
              (p "bank" "btr" z-2 btr-0) (p "bank" "mtr" z-2 mtr-0)
              (p "bank" "c" z-2 c) (p "bank" "m" z-2 m)
              (p "bank" "b" z-2 b)
              (p "merc" "bank-conf-decommit" z-1 (hash ncb bank-conf))
              (p "merc" "btr" z-1 btr-0) (prec z-2 1 z-1 2)
              (prec z-1 1 z-2 0) (prec z-1 3 z-0 1) (prec z-1 4 z-0 2)
              (uniq-at btr-0 z-2 1)))
          (exists ((z-2 z-3 strd))
            (and (p "bank" z-2 2) (p "merc" z-3 5)
              (p "bank" "merc-conf-decommit" z-2
                (hash ncm item merc-conf))
              (p "bank" "account" z-2 account)
              (p "bank" "cost" z-2 cost) (p "bank" "n" z-2 n)
              (p "bank" "ncb" z-2 ncb)
              (p "bank" "bank-conf" z-2 bank-conf)
              (p "bank" "btr" z-2 btr-0) (p "bank" "mtr" z-2 mtr-1)
              (p "bank" "c" z-2 c) (p "bank" "m" z-2 m)
              (p "bank" "b" z-2 b)
              (p "merc" "for-bank" z-3
                (enc n cost account bank-conf ncb
                  (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
              (p "merc" "bank-conf-commit" z-3
                (hash n (hash ncb bank-conf)))
              (p "merc" "bank-conf-decommit" z-3 (hash ncb bank-conf))
              (p "merc" "cost" z-3 cost) (p "merc" "n" z-3 n)
              (p "merc" "ncm" z-3 ncm) (p "merc" "item" z-3 item)
              (p "merc" "merc-conf" z-3 merc-conf)
              (p "merc" "btr" z-3 btr-0) (p "merc" "mtr" z-3 mtr-1)
              (p "merc" "c" z-3 c) (p "merc" "m" z-3 m)
              (p "merc" "b" z-3 b) (prec z-0 0 z-3 0) (prec z-2 1 z-3 2)
              (prec z-3 1 z-2 0) (prec z-3 3 z-0 1) (prec z-3 4 z-0 2)
              (uniq-at mtr-1 z-3 1) (uniq-at btr-0 z-2 1)))))))
  (operation nonce-test (displaced 4 2 merc 2) n (3 0)
    (enc n cost item merc-conf ncm (hash n (hash ncb bank-conf))
      (sign
        (order c m b cost
          (enc n cost account bank-conf ncb
            (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
        (privk "sig" c)) (pubk "enc" m)))
  (strand-map 0 1 2 3)
  (traces
    ((recv
       (enc
         (payreq c m b (hash cost n) (hash ncm item merc-conf) mtr
           (cat
             (sign
               (order c m b cost
                 (enc n cost account bank-conf ncb
                   (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
               (privk "sig" c))
             (enc n cost account bank-conf ncb
               (hash n (hash ncm item merc-conf)) (pubk "enc" b))))
         (pubk "enc" b)))
      (send
        (enc (hash ncb bank-conf)
          (sign
            (bconf
              (hash c m b n cost (hash n (hash ncm item merc-conf))) btr
              mtr) (privk "sig" b)) (pubk "enc" m))))
    ((send
       (enc n cost item merc-conf ncm (hash n (hash ncb bank-conf))
         (sign
           (order c m b cost
             (enc n cost account bank-conf ncb
               (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
           (privk "sig" c)) (pubk "enc" m)))
      (recv
        (sign
          (bconf (hash c m b n cost (hash n (hash ncm item merc-conf)))
            btr-0 mtr-1) (privk "sig" b)))
      (recv
        (sign
          (mconf (hash c m b n item cost (hash n (hash ncb bank-conf)))
            btr-0 mtr-1) (privk "sig" m))))
    ((recv
       (enc n cost item merc-conf ncm (hash n (hash ncb bank-conf))
         (sign
           (order c m b cost
             (enc n cost account bank-conf ncb
               (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
           (privk "sig" c)) (pubk "enc" m)))
      (send
        (enc
          (payreq c m b (hash cost n) (hash ncm item merc-conf) mtr-0
            (cat
              (sign
                (order c m b cost
                  (enc n cost account bank-conf ncb
                    (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
                (privk "sig" c))
              (enc n cost account bank-conf ncb
                (hash n (hash ncm item merc-conf)) (pubk "enc" b))))
          (pubk "enc" b))))
    ((recv
       (enc
         (payreq c m b (hash cost n) (hash ncm item merc-conf) mtr-1
           (cat
             (sign
               (order c m b cost
                 (enc n cost account-0 bank-conf-0 ncb-0
                   (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
               (privk "sig" c))
             (enc n cost account-0 bank-conf-0 ncb-0
               (hash n (hash ncm item merc-conf)) (pubk "enc" b))))
         (pubk "enc" b)))
      (send
        (enc (hash ncb-0 bank-conf-0)
          (sign
            (bconf
              (hash c m b n cost (hash n (hash ncm item merc-conf)))
              btr-0 mtr-1) (privk "sig" b)) (pubk "enc" m)))))
  (label 27)
  (parent 24)
  (unrealized (1 1) (1 2) (3 0))
  (maps
    ((0 1 2)
      ((account account) (cost cost) (n n) (ncb ncb) (ncm ncm)
        (item item) (bank-conf bank-conf) (btr btr) (mtr mtr)
        (merc-conf merc-conf) (mtr-0 mtr-0) (btr-0 btr-0) (mtr-1 mtr-1)
        (c c) (m m) (b b))))
  (comment "1 in cohort - 1 not yet seen"))

(defskeleton minipay
  (vars (account account-0 acct) (cost amount) (n ncb ncm ncb-0 data)
    (item merchandise)
    (bank-conf btr mtr merc-conf mtr-0 btr-0 mtr-1 bank-conf-0 mtr-2
      text) (c m b name))
  (defstrand bank 2 (merc-conf-decommit (hash ncm item merc-conf))
    (account account) (cost cost) (n n) (ncb ncb) (bank-conf bank-conf)
    (btr btr) (mtr mtr) (c c) (m m) (b b))
  (defstrand cust 3 (account account) (cost cost) (n n) (ncb ncb)
    (ncm ncm) (item item) (merc-conf merc-conf) (bank-conf bank-conf)
    (btr btr-0) (mtr mtr-1) (c c) (m m) (b b))
  (defstrand merc 2
    (for-bank
      (enc n cost account bank-conf ncb
        (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
    (bank-conf-commit (hash n (hash ncb bank-conf))) (cost cost) (n n)
    (ncm ncm) (item item) (merc-conf merc-conf) (mtr mtr-0) (c c) (m m)
    (b b))
  (defstrand bank 2 (merc-conf-decommit (hash ncm item merc-conf))
    (account account-0) (cost cost) (n n) (ncb ncb-0)
    (bank-conf bank-conf-0) (btr btr-0) (mtr mtr-1) (c c) (m m) (b b))
  (defstrand merc 2
    (for-bank
      (enc n cost account bank-conf ncb
        (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
    (bank-conf-commit (hash n (hash ncb bank-conf))) (cost cost) (n n)
    (ncm ncm) (item item) (merc-conf merc-conf) (mtr mtr-2) (c c) (m m)
    (b b))
  (precedes ((1 0) (2 0)) ((1 0) (4 0)) ((2 1) (0 0)) ((3 1) (1 1))
    ((4 1) (3 0)))
  (non-orig (privk "enc" m) (privk "sig" c) (privk "sig" m)
    (privk "sig" b))
  (uniq-orig n ncb ncm btr mtr-0 btr-0 mtr-2)
  (facts (neq ncm ncb) (neq n ncm) (neq n ncb))
  (goals
    (forall
      ((account acct) (cost amount) (n ncb ncm data) (item merchandise)
        (bank-conf btr mtr merc-conf mtr-0 btr-0 mtr-1 text)
        (c m b name) (z z-0 z-1 strd))
      (implies
        (and (p "bank" z 2) (p "cust" z-0 3) (p "merc" z-1 2)
          (p "bank" "merc-conf-decommit" z (hash ncm item merc-conf))
          (p "bank" "account" z account) (p "bank" "cost" z cost)
          (p "bank" "n" z n) (p "bank" "ncb" z ncb)
          (p "bank" "bank-conf" z bank-conf) (p "bank" "btr" z btr)
          (p "bank" "mtr" z mtr) (p "bank" "c" z c) (p "bank" "m" z m)
          (p "bank" "b" z b) (p "cust" "account" z-0 account)
          (p "cust" "cost" z-0 cost) (p "cust" "n" z-0 n)
          (p "cust" "ncb" z-0 ncb) (p "cust" "ncm" z-0 ncm)
          (p "cust" "item" z-0 item)
          (p "cust" "merc-conf" z-0 merc-conf)
          (p "cust" "bank-conf" z-0 bank-conf)
          (p "cust" "btr" z-0 btr-0) (p "cust" "mtr" z-0 mtr-1)
          (p "cust" "c" z-0 c) (p "cust" "m" z-0 m) (p "cust" "b" z-0 b)
          (p "merc" "for-bank" z-1
            (enc n cost account bank-conf ncb
              (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
          (p "merc" "bank-conf-commit" z-1
            (hash n (hash ncb bank-conf))) (p "merc" "cost" z-1 cost)
          (p "merc" "n" z-1 n) (p "merc" "ncm" z-1 ncm)
          (p "merc" "item" z-1 item)
          (p "merc" "merc-conf" z-1 merc-conf)
          (p "merc" "mtr" z-1 mtr-0) (p "merc" "c" z-1 c)
          (p "merc" "m" z-1 m) (p "merc" "b" z-1 b) (prec z-0 0 z-1 0)
          (prec z-1 1 z 0) (non (privk "enc" m)) (non (privk "sig" c))
          (non (privk "sig" m)) (non (privk "sig" b)) (uniq-at btr z 1)
          (uniq-at mtr-0 z-1 1) (uniq-at ncm z-0 0) (uniq-at n z-0 0)
          (uniq-at ncb z-0 0) (fact neq n ncb) (fact neq n ncm)
          (fact neq ncm ncb))
        (or
          (and (= mtr-0 mtr) (= btr-0 btr) (= mtr-1 mtr)
            (p "merc" z-1 5) (p "cust" "btr" z-0 btr)
            (p "cust" "mtr" z-0 mtr)
            (p "merc" "bank-conf-decommit" z-1 (hash ncb bank-conf))
            (p "merc" "btr" z-1 btr) (p "merc" "mtr" z-1 mtr)
            (prec z 1 z-1 2) (prec z-1 3 z-0 1) (prec z-1 4 z-0 2)
            (uniq-at mtr z-1 1))
          (exists ((z-2 strd))
            (and (= btr-0 btr) (= mtr-1 mtr) (p "merc" z-2 5)
              (p "cust" "btr" z-0 btr) (p "cust" "mtr" z-0 mtr)
              (p "merc" "for-bank" z-2
                (enc n cost account bank-conf ncb
                  (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
              (p "merc" "bank-conf-commit" z-2
                (hash n (hash ncb bank-conf)))
              (p "merc" "bank-conf-decommit" z-2 (hash ncb bank-conf))
              (p "merc" "cost" z-2 cost) (p "merc" "n" z-2 n)
              (p "merc" "ncm" z-2 ncm) (p "merc" "item" z-2 item)
              (p "merc" "merc-conf" z-2 merc-conf)
              (p "merc" "btr" z-2 btr) (p "merc" "mtr" z-2 mtr)
              (p "merc" "c" z-2 c) (p "merc" "m" z-2 m)
              (p "merc" "b" z-2 b) (prec z 1 z-2 2) (prec z-0 0 z-2 0)
              (prec z-2 1 z 0) (prec z-2 3 z-0 1) (prec z-2 4 z-0 2)
              (uniq-at mtr z-2 1)))
          (exists ((z-2 strd))
            (and (= mtr-1 mtr-0) (p "bank" z-2 2) (p "merc" z-1 5)
              (p "cust" "mtr" z-0 mtr-0)
              (p "bank" "merc-conf-decommit" z-2
                (hash ncm item merc-conf))
              (p "bank" "account" z-2 account)
              (p "bank" "cost" z-2 cost) (p "bank" "n" z-2 n)
              (p "bank" "ncb" z-2 ncb)
              (p "bank" "bank-conf" z-2 bank-conf)
              (p "bank" "btr" z-2 btr-0) (p "bank" "mtr" z-2 mtr-0)
              (p "bank" "c" z-2 c) (p "bank" "m" z-2 m)
              (p "bank" "b" z-2 b)
              (p "merc" "bank-conf-decommit" z-1 (hash ncb bank-conf))
              (p "merc" "btr" z-1 btr-0) (prec z-2 1 z-1 2)
              (prec z-1 1 z-2 0) (prec z-1 3 z-0 1) (prec z-1 4 z-0 2)
              (uniq-at btr-0 z-2 1)))
          (exists ((z-2 z-3 strd))
            (and (p "bank" z-2 2) (p "merc" z-3 5)
              (p "bank" "merc-conf-decommit" z-2
                (hash ncm item merc-conf))
              (p "bank" "account" z-2 account)
              (p "bank" "cost" z-2 cost) (p "bank" "n" z-2 n)
              (p "bank" "ncb" z-2 ncb)
              (p "bank" "bank-conf" z-2 bank-conf)
              (p "bank" "btr" z-2 btr-0) (p "bank" "mtr" z-2 mtr-1)
              (p "bank" "c" z-2 c) (p "bank" "m" z-2 m)
              (p "bank" "b" z-2 b)
              (p "merc" "for-bank" z-3
                (enc n cost account bank-conf ncb
                  (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
              (p "merc" "bank-conf-commit" z-3
                (hash n (hash ncb bank-conf)))
              (p "merc" "bank-conf-decommit" z-3 (hash ncb bank-conf))
              (p "merc" "cost" z-3 cost) (p "merc" "n" z-3 n)
              (p "merc" "ncm" z-3 ncm) (p "merc" "item" z-3 item)
              (p "merc" "merc-conf" z-3 merc-conf)
              (p "merc" "btr" z-3 btr-0) (p "merc" "mtr" z-3 mtr-1)
              (p "merc" "c" z-3 c) (p "merc" "m" z-3 m)
              (p "merc" "b" z-3 b) (prec z-0 0 z-3 0) (prec z-2 1 z-3 2)
              (prec z-3 1 z-2 0) (prec z-3 3 z-0 1) (prec z-3 4 z-0 2)
              (uniq-at mtr-1 z-3 1) (uniq-at btr-0 z-2 1)))))))
  (operation nonce-test (added-strand merc 2) n (3 0)
    (enc n cost item merc-conf ncm (hash n (hash ncb bank-conf))
      (sign
        (order c m b cost
          (enc n cost account bank-conf ncb
            (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
        (privk "sig" c)) (pubk "enc" m)))
  (strand-map 0 1 2 3)
  (traces
    ((recv
       (enc
         (payreq c m b (hash cost n) (hash ncm item merc-conf) mtr
           (cat
             (sign
               (order c m b cost
                 (enc n cost account bank-conf ncb
                   (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
               (privk "sig" c))
             (enc n cost account bank-conf ncb
               (hash n (hash ncm item merc-conf)) (pubk "enc" b))))
         (pubk "enc" b)))
      (send
        (enc (hash ncb bank-conf)
          (sign
            (bconf
              (hash c m b n cost (hash n (hash ncm item merc-conf))) btr
              mtr) (privk "sig" b)) (pubk "enc" m))))
    ((send
       (enc n cost item merc-conf ncm (hash n (hash ncb bank-conf))
         (sign
           (order c m b cost
             (enc n cost account bank-conf ncb
               (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
           (privk "sig" c)) (pubk "enc" m)))
      (recv
        (sign
          (bconf (hash c m b n cost (hash n (hash ncm item merc-conf)))
            btr-0 mtr-1) (privk "sig" b)))
      (recv
        (sign
          (mconf (hash c m b n item cost (hash n (hash ncb bank-conf)))
            btr-0 mtr-1) (privk "sig" m))))
    ((recv
       (enc n cost item merc-conf ncm (hash n (hash ncb bank-conf))
         (sign
           (order c m b cost
             (enc n cost account bank-conf ncb
               (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
           (privk "sig" c)) (pubk "enc" m)))
      (send
        (enc
          (payreq c m b (hash cost n) (hash ncm item merc-conf) mtr-0
            (cat
              (sign
                (order c m b cost
                  (enc n cost account bank-conf ncb
                    (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
                (privk "sig" c))
              (enc n cost account bank-conf ncb
                (hash n (hash ncm item merc-conf)) (pubk "enc" b))))
          (pubk "enc" b))))
    ((recv
       (enc
         (payreq c m b (hash cost n) (hash ncm item merc-conf) mtr-1
           (cat
             (sign
               (order c m b cost
                 (enc n cost account-0 bank-conf-0 ncb-0
                   (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
               (privk "sig" c))
             (enc n cost account-0 bank-conf-0 ncb-0
               (hash n (hash ncm item merc-conf)) (pubk "enc" b))))
         (pubk "enc" b)))
      (send
        (enc (hash ncb-0 bank-conf-0)
          (sign
            (bconf
              (hash c m b n cost (hash n (hash ncm item merc-conf)))
              btr-0 mtr-1) (privk "sig" b)) (pubk "enc" m))))
    ((recv
       (enc n cost item merc-conf ncm (hash n (hash ncb bank-conf))
         (sign
           (order c m b cost
             (enc n cost account bank-conf ncb
               (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
           (privk "sig" c)) (pubk "enc" m)))
      (send
        (enc
          (payreq c m b (hash cost n) (hash ncm item merc-conf) mtr-2
            (cat
              (sign
                (order c m b cost
                  (enc n cost account bank-conf ncb
                    (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
                (privk "sig" c))
              (enc n cost account bank-conf ncb
                (hash n (hash ncm item merc-conf)) (pubk "enc" b))))
          (pubk "enc" b)))))
  (label 28)
  (parent 24)
  (unrealized (1 1) (1 2) (3 0))
  (maps
    ((0 1 2)
      ((account account) (cost cost) (n n) (ncb ncb) (ncm ncm)
        (item item) (bank-conf bank-conf) (btr btr) (mtr mtr)
        (merc-conf merc-conf) (mtr-0 mtr-0) (btr-0 btr-0) (mtr-1 mtr-1)
        (c c) (m m) (b b))))
  (comment "1 in cohort - 1 not yet seen"))

(defskeleton minipay
  (vars (account acct) (cost amount) (n ncb ncm data) (item merchandise)
    (bank-conf btr mtr merc-conf text) (c m b name))
  (defstrand bank 2 (merc-conf-decommit (hash ncm item merc-conf))
    (account account) (cost cost) (n n) (ncb ncb) (bank-conf bank-conf)
    (btr btr) (mtr mtr) (c c) (m m) (b b))
  (defstrand cust 3 (account account) (cost cost) (n n) (ncb ncb)
    (ncm ncm) (item item) (merc-conf merc-conf) (bank-conf bank-conf)
    (btr btr) (mtr mtr) (c c) (m m) (b b))
  (defstrand merc 5
    (for-bank
      (enc n cost account bank-conf ncb
        (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
    (bank-conf-commit (hash n (hash ncb bank-conf)))
    (bank-conf-decommit (hash ncb bank-conf)) (cost cost) (n n)
    (ncm ncm) (item item) (merc-conf merc-conf) (btr btr) (mtr mtr)
    (c c) (m m) (b b))
  (precedes ((0 1) (2 2)) ((1 0) (2 0)) ((2 1) (0 0)) ((2 3) (1 1))
    ((2 4) (1 2)))
  (non-orig (privk "enc" m) (privk "sig" c) (privk "sig" m)
    (privk "sig" b))
  (uniq-orig n ncb ncm btr mtr)
  (facts (neq ncm ncb) (neq n ncm) (neq n ncb))
  (goals
    (forall
      ((account acct) (cost amount) (n ncb ncm data) (item merchandise)
        (bank-conf btr mtr merc-conf mtr-0 btr-0 mtr-1 text)
        (c m b name) (z z-0 z-1 strd))
      (implies
        (and (p "bank" z 2) (p "cust" z-0 3) (p "merc" z-1 2)
          (p "bank" "merc-conf-decommit" z (hash ncm item merc-conf))
          (p "bank" "account" z account) (p "bank" "cost" z cost)
          (p "bank" "n" z n) (p "bank" "ncb" z ncb)
          (p "bank" "bank-conf" z bank-conf) (p "bank" "btr" z btr)
          (p "bank" "mtr" z mtr) (p "bank" "c" z c) (p "bank" "m" z m)
          (p "bank" "b" z b) (p "cust" "account" z-0 account)
          (p "cust" "cost" z-0 cost) (p "cust" "n" z-0 n)
          (p "cust" "ncb" z-0 ncb) (p "cust" "ncm" z-0 ncm)
          (p "cust" "item" z-0 item)
          (p "cust" "merc-conf" z-0 merc-conf)
          (p "cust" "bank-conf" z-0 bank-conf)
          (p "cust" "btr" z-0 btr-0) (p "cust" "mtr" z-0 mtr-1)
          (p "cust" "c" z-0 c) (p "cust" "m" z-0 m) (p "cust" "b" z-0 b)
          (p "merc" "for-bank" z-1
            (enc n cost account bank-conf ncb
              (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
          (p "merc" "bank-conf-commit" z-1
            (hash n (hash ncb bank-conf))) (p "merc" "cost" z-1 cost)
          (p "merc" "n" z-1 n) (p "merc" "ncm" z-1 ncm)
          (p "merc" "item" z-1 item)
          (p "merc" "merc-conf" z-1 merc-conf)
          (p "merc" "mtr" z-1 mtr-0) (p "merc" "c" z-1 c)
          (p "merc" "m" z-1 m) (p "merc" "b" z-1 b) (prec z-0 0 z-1 0)
          (prec z-1 1 z 0) (non (privk "enc" m)) (non (privk "sig" c))
          (non (privk "sig" m)) (non (privk "sig" b)) (uniq-at btr z 1)
          (uniq-at mtr-0 z-1 1) (uniq-at ncm z-0 0) (uniq-at n z-0 0)
          (uniq-at ncb z-0 0) (fact neq n ncb) (fact neq n ncm)
          (fact neq ncm ncb))
        (or
          (and (= mtr-0 mtr) (= btr-0 btr) (= mtr-1 mtr)
            (p "merc" z-1 5) (p "cust" "btr" z-0 btr)
            (p "cust" "mtr" z-0 mtr)
            (p "merc" "bank-conf-decommit" z-1 (hash ncb bank-conf))
            (p "merc" "btr" z-1 btr) (p "merc" "mtr" z-1 mtr)
            (prec z 1 z-1 2) (prec z-1 3 z-0 1) (prec z-1 4 z-0 2)
            (uniq-at mtr z-1 1))
          (exists ((z-2 strd))
            (and (= btr-0 btr) (= mtr-1 mtr) (p "merc" z-2 5)
              (p "cust" "btr" z-0 btr) (p "cust" "mtr" z-0 mtr)
              (p "merc" "for-bank" z-2
                (enc n cost account bank-conf ncb
                  (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
              (p "merc" "bank-conf-commit" z-2
                (hash n (hash ncb bank-conf)))
              (p "merc" "bank-conf-decommit" z-2 (hash ncb bank-conf))
              (p "merc" "cost" z-2 cost) (p "merc" "n" z-2 n)
              (p "merc" "ncm" z-2 ncm) (p "merc" "item" z-2 item)
              (p "merc" "merc-conf" z-2 merc-conf)
              (p "merc" "btr" z-2 btr) (p "merc" "mtr" z-2 mtr)
              (p "merc" "c" z-2 c) (p "merc" "m" z-2 m)
              (p "merc" "b" z-2 b) (prec z 1 z-2 2) (prec z-0 0 z-2 0)
              (prec z-2 1 z 0) (prec z-2 3 z-0 1) (prec z-2 4 z-0 2)
              (uniq-at mtr z-2 1)))
          (exists ((z-2 strd))
            (and (= mtr-1 mtr-0) (p "bank" z-2 2) (p "merc" z-1 5)
              (p "cust" "mtr" z-0 mtr-0)
              (p "bank" "merc-conf-decommit" z-2
                (hash ncm item merc-conf))
              (p "bank" "account" z-2 account)
              (p "bank" "cost" z-2 cost) (p "bank" "n" z-2 n)
              (p "bank" "ncb" z-2 ncb)
              (p "bank" "bank-conf" z-2 bank-conf)
              (p "bank" "btr" z-2 btr-0) (p "bank" "mtr" z-2 mtr-0)
              (p "bank" "c" z-2 c) (p "bank" "m" z-2 m)
              (p "bank" "b" z-2 b)
              (p "merc" "bank-conf-decommit" z-1 (hash ncb bank-conf))
              (p "merc" "btr" z-1 btr-0) (prec z-2 1 z-1 2)
              (prec z-1 1 z-2 0) (prec z-1 3 z-0 1) (prec z-1 4 z-0 2)
              (uniq-at btr-0 z-2 1)))
          (exists ((z-2 z-3 strd))
            (and (p "bank" z-2 2) (p "merc" z-3 5)
              (p "bank" "merc-conf-decommit" z-2
                (hash ncm item merc-conf))
              (p "bank" "account" z-2 account)
              (p "bank" "cost" z-2 cost) (p "bank" "n" z-2 n)
              (p "bank" "ncb" z-2 ncb)
              (p "bank" "bank-conf" z-2 bank-conf)
              (p "bank" "btr" z-2 btr-0) (p "bank" "mtr" z-2 mtr-1)
              (p "bank" "c" z-2 c) (p "bank" "m" z-2 m)
              (p "bank" "b" z-2 b)
              (p "merc" "for-bank" z-3
                (enc n cost account bank-conf ncb
                  (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
              (p "merc" "bank-conf-commit" z-3
                (hash n (hash ncb bank-conf)))
              (p "merc" "bank-conf-decommit" z-3 (hash ncb bank-conf))
              (p "merc" "cost" z-3 cost) (p "merc" "n" z-3 n)
              (p "merc" "ncm" z-3 ncm) (p "merc" "item" z-3 item)
              (p "merc" "merc-conf" z-3 merc-conf)
              (p "merc" "btr" z-3 btr-0) (p "merc" "mtr" z-3 mtr-1)
              (p "merc" "c" z-3 c) (p "merc" "m" z-3 m)
              (p "merc" "b" z-3 b) (prec z-0 0 z-3 0) (prec z-2 1 z-3 2)
              (prec z-3 1 z-2 0) (prec z-3 3 z-0 1) (prec z-3 4 z-0 2)
              (uniq-at mtr-1 z-3 1) (uniq-at btr-0 z-2 1)))))))
  (operation encryption-test (displaced 2 3 merc 5)
    (sign
      (mconf (hash c m b n item cost (hash n (hash ncb bank-conf))) btr
        mtr) (privk "sig" m)) (1 2))
  (strand-map 0 1 2)
  (traces
    ((recv
       (enc
         (payreq c m b (hash cost n) (hash ncm item merc-conf) mtr
           (cat
             (sign
               (order c m b cost
                 (enc n cost account bank-conf ncb
                   (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
               (privk "sig" c))
             (enc n cost account bank-conf ncb
               (hash n (hash ncm item merc-conf)) (pubk "enc" b))))
         (pubk "enc" b)))
      (send
        (enc (hash ncb bank-conf)
          (sign
            (bconf
              (hash c m b n cost (hash n (hash ncm item merc-conf))) btr
              mtr) (privk "sig" b)) (pubk "enc" m))))
    ((send
       (enc n cost item merc-conf ncm (hash n (hash ncb bank-conf))
         (sign
           (order c m b cost
             (enc n cost account bank-conf ncb
               (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
           (privk "sig" c)) (pubk "enc" m)))
      (recv
        (sign
          (bconf (hash c m b n cost (hash n (hash ncm item merc-conf)))
            btr mtr) (privk "sig" b)))
      (recv
        (sign
          (mconf (hash c m b n item cost (hash n (hash ncb bank-conf)))
            btr mtr) (privk "sig" m))))
    ((recv
       (enc n cost item merc-conf ncm (hash n (hash ncb bank-conf))
         (sign
           (order c m b cost
             (enc n cost account bank-conf ncb
               (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
           (privk "sig" c)) (pubk "enc" m)))
      (send
        (enc
          (payreq c m b (hash cost n) (hash ncm item merc-conf) mtr
            (cat
              (sign
                (order c m b cost
                  (enc n cost account bank-conf ncb
                    (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
                (privk "sig" c))
              (enc n cost account bank-conf ncb
                (hash n (hash ncm item merc-conf)) (pubk "enc" b))))
          (pubk "enc" b)))
      (recv
        (enc (hash ncb bank-conf)
          (sign
            (bconf
              (hash c m b n cost (hash n (hash ncm item merc-conf))) btr
              mtr) (privk "sig" b)) (pubk "enc" m)))
      (send
        (sign
          (bconf (hash c m b n cost (hash n (hash ncm item merc-conf)))
            btr mtr) (privk "sig" b)))
      (send
        (sign
          (mconf (hash c m b n item cost (hash n (hash ncb bank-conf)))
            btr mtr) (privk "sig" m)))))
  (label 29)
  (parent 25)
  (realized)
  (shape)
  (satisfies yes)
  (maps
    ((0 1 2)
      ((account account) (cost cost) (n n) (ncb ncb) (ncm ncm)
        (item item) (bank-conf bank-conf) (btr btr) (mtr mtr)
        (merc-conf merc-conf) (mtr-0 mtr) (btr-0 btr) (mtr-1 mtr) (c c)
        (m m) (b b))))
  (origs (mtr (2 1)) (btr (0 1)) (ncb (1 0)) (n (1 0)) (ncm (1 0))))

(defskeleton minipay
  (vars (account acct) (cost amount) (n ncb ncm data) (item merchandise)
    (bank-conf btr mtr merc-conf mtr-0 text) (c m b name))
  (defstrand bank 2 (merc-conf-decommit (hash ncm item merc-conf))
    (account account) (cost cost) (n n) (ncb ncb) (bank-conf bank-conf)
    (btr btr) (mtr mtr) (c c) (m m) (b b))
  (defstrand cust 3 (account account) (cost cost) (n n) (ncb ncb)
    (ncm ncm) (item item) (merc-conf merc-conf) (bank-conf bank-conf)
    (btr btr) (mtr mtr) (c c) (m m) (b b))
  (defstrand merc 2
    (for-bank
      (enc n cost account bank-conf ncb
        (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
    (bank-conf-commit (hash n (hash ncb bank-conf))) (cost cost) (n n)
    (ncm ncm) (item item) (merc-conf merc-conf) (mtr mtr-0) (c c) (m m)
    (b b))
  (defstrand merc 4
    (for-bank
      (enc n cost account bank-conf ncb
        (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
    (bank-conf-commit (hash n (hash ncb bank-conf)))
    (bank-conf-decommit (hash ncb bank-conf)) (cost cost) (n n)
    (ncm ncm) (item item) (merc-conf merc-conf) (btr btr) (mtr mtr)
    (c c) (m m) (b b))
  (precedes ((0 1) (3 2)) ((1 0) (2 0)) ((1 0) (3 0)) ((2 1) (0 0))
    ((3 1) (0 0)) ((3 3) (1 1)))
  (non-orig (privk "enc" m) (privk "sig" c) (privk "sig" m)
    (privk "sig" b))
  (uniq-orig n ncb ncm btr mtr mtr-0)
  (facts (neq ncm ncb) (neq n ncm) (neq n ncb))
  (goals
    (forall
      ((account acct) (cost amount) (n ncb ncm data) (item merchandise)
        (bank-conf btr mtr merc-conf mtr-0 btr-0 mtr-1 text)
        (c m b name) (z z-0 z-1 strd))
      (implies
        (and (p "bank" z 2) (p "cust" z-0 3) (p "merc" z-1 2)
          (p "bank" "merc-conf-decommit" z (hash ncm item merc-conf))
          (p "bank" "account" z account) (p "bank" "cost" z cost)
          (p "bank" "n" z n) (p "bank" "ncb" z ncb)
          (p "bank" "bank-conf" z bank-conf) (p "bank" "btr" z btr)
          (p "bank" "mtr" z mtr) (p "bank" "c" z c) (p "bank" "m" z m)
          (p "bank" "b" z b) (p "cust" "account" z-0 account)
          (p "cust" "cost" z-0 cost) (p "cust" "n" z-0 n)
          (p "cust" "ncb" z-0 ncb) (p "cust" "ncm" z-0 ncm)
          (p "cust" "item" z-0 item)
          (p "cust" "merc-conf" z-0 merc-conf)
          (p "cust" "bank-conf" z-0 bank-conf)
          (p "cust" "btr" z-0 btr-0) (p "cust" "mtr" z-0 mtr-1)
          (p "cust" "c" z-0 c) (p "cust" "m" z-0 m) (p "cust" "b" z-0 b)
          (p "merc" "for-bank" z-1
            (enc n cost account bank-conf ncb
              (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
          (p "merc" "bank-conf-commit" z-1
            (hash n (hash ncb bank-conf))) (p "merc" "cost" z-1 cost)
          (p "merc" "n" z-1 n) (p "merc" "ncm" z-1 ncm)
          (p "merc" "item" z-1 item)
          (p "merc" "merc-conf" z-1 merc-conf)
          (p "merc" "mtr" z-1 mtr-0) (p "merc" "c" z-1 c)
          (p "merc" "m" z-1 m) (p "merc" "b" z-1 b) (prec z-0 0 z-1 0)
          (prec z-1 1 z 0) (non (privk "enc" m)) (non (privk "sig" c))
          (non (privk "sig" m)) (non (privk "sig" b)) (uniq-at btr z 1)
          (uniq-at mtr-0 z-1 1) (uniq-at ncm z-0 0) (uniq-at n z-0 0)
          (uniq-at ncb z-0 0) (fact neq n ncb) (fact neq n ncm)
          (fact neq ncm ncb))
        (or
          (and (= mtr-0 mtr) (= btr-0 btr) (= mtr-1 mtr)
            (p "merc" z-1 5) (p "cust" "btr" z-0 btr)
            (p "cust" "mtr" z-0 mtr)
            (p "merc" "bank-conf-decommit" z-1 (hash ncb bank-conf))
            (p "merc" "btr" z-1 btr) (p "merc" "mtr" z-1 mtr)
            (prec z 1 z-1 2) (prec z-1 3 z-0 1) (prec z-1 4 z-0 2)
            (uniq-at mtr z-1 1))
          (exists ((z-2 strd))
            (and (= btr-0 btr) (= mtr-1 mtr) (p "merc" z-2 5)
              (p "cust" "btr" z-0 btr) (p "cust" "mtr" z-0 mtr)
              (p "merc" "for-bank" z-2
                (enc n cost account bank-conf ncb
                  (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
              (p "merc" "bank-conf-commit" z-2
                (hash n (hash ncb bank-conf)))
              (p "merc" "bank-conf-decommit" z-2 (hash ncb bank-conf))
              (p "merc" "cost" z-2 cost) (p "merc" "n" z-2 n)
              (p "merc" "ncm" z-2 ncm) (p "merc" "item" z-2 item)
              (p "merc" "merc-conf" z-2 merc-conf)
              (p "merc" "btr" z-2 btr) (p "merc" "mtr" z-2 mtr)
              (p "merc" "c" z-2 c) (p "merc" "m" z-2 m)
              (p "merc" "b" z-2 b) (prec z 1 z-2 2) (prec z-0 0 z-2 0)
              (prec z-2 1 z 0) (prec z-2 3 z-0 1) (prec z-2 4 z-0 2)
              (uniq-at mtr z-2 1)))
          (exists ((z-2 strd))
            (and (= mtr-1 mtr-0) (p "bank" z-2 2) (p "merc" z-1 5)
              (p "cust" "mtr" z-0 mtr-0)
              (p "bank" "merc-conf-decommit" z-2
                (hash ncm item merc-conf))
              (p "bank" "account" z-2 account)
              (p "bank" "cost" z-2 cost) (p "bank" "n" z-2 n)
              (p "bank" "ncb" z-2 ncb)
              (p "bank" "bank-conf" z-2 bank-conf)
              (p "bank" "btr" z-2 btr-0) (p "bank" "mtr" z-2 mtr-0)
              (p "bank" "c" z-2 c) (p "bank" "m" z-2 m)
              (p "bank" "b" z-2 b)
              (p "merc" "bank-conf-decommit" z-1 (hash ncb bank-conf))
              (p "merc" "btr" z-1 btr-0) (prec z-2 1 z-1 2)
              (prec z-1 1 z-2 0) (prec z-1 3 z-0 1) (prec z-1 4 z-0 2)
              (uniq-at btr-0 z-2 1)))
          (exists ((z-2 z-3 strd))
            (and (p "bank" z-2 2) (p "merc" z-3 5)
              (p "bank" "merc-conf-decommit" z-2
                (hash ncm item merc-conf))
              (p "bank" "account" z-2 account)
              (p "bank" "cost" z-2 cost) (p "bank" "n" z-2 n)
              (p "bank" "ncb" z-2 ncb)
              (p "bank" "bank-conf" z-2 bank-conf)
              (p "bank" "btr" z-2 btr-0) (p "bank" "mtr" z-2 mtr-1)
              (p "bank" "c" z-2 c) (p "bank" "m" z-2 m)
              (p "bank" "b" z-2 b)
              (p "merc" "for-bank" z-3
                (enc n cost account bank-conf ncb
                  (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
              (p "merc" "bank-conf-commit" z-3
                (hash n (hash ncb bank-conf)))
              (p "merc" "bank-conf-decommit" z-3 (hash ncb bank-conf))
              (p "merc" "cost" z-3 cost) (p "merc" "n" z-3 n)
              (p "merc" "ncm" z-3 ncm) (p "merc" "item" z-3 item)
              (p "merc" "merc-conf" z-3 merc-conf)
              (p "merc" "btr" z-3 btr-0) (p "merc" "mtr" z-3 mtr-1)
              (p "merc" "c" z-3 c) (p "merc" "m" z-3 m)
              (p "merc" "b" z-3 b) (prec z-0 0 z-3 0) (prec z-2 1 z-3 2)
              (prec z-3 1 z-2 0) (prec z-3 3 z-0 1) (prec z-3 4 z-0 2)
              (uniq-at mtr-1 z-3 1) (uniq-at btr-0 z-2 1)))))))
  (operation nonce-test
    (contracted
      (for-bank
        (enc n cost account bank-conf ncb
          (hash n (hash ncm item merc-conf)) (pubk "enc" b)))) ncm (3 0)
    (enc n cost item merc-conf ncm (hash n (hash ncb bank-conf))
      (sign
        (order c m b cost
          (enc n cost account bank-conf ncb
            (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
        (privk "sig" c)) (pubk "enc" m)))
  (strand-map 0 1 2 3)
  (traces
    ((recv
       (enc
         (payreq c m b (hash cost n) (hash ncm item merc-conf) mtr
           (cat
             (sign
               (order c m b cost
                 (enc n cost account bank-conf ncb
                   (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
               (privk "sig" c))
             (enc n cost account bank-conf ncb
               (hash n (hash ncm item merc-conf)) (pubk "enc" b))))
         (pubk "enc" b)))
      (send
        (enc (hash ncb bank-conf)
          (sign
            (bconf
              (hash c m b n cost (hash n (hash ncm item merc-conf))) btr
              mtr) (privk "sig" b)) (pubk "enc" m))))
    ((send
       (enc n cost item merc-conf ncm (hash n (hash ncb bank-conf))
         (sign
           (order c m b cost
             (enc n cost account bank-conf ncb
               (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
           (privk "sig" c)) (pubk "enc" m)))
      (recv
        (sign
          (bconf (hash c m b n cost (hash n (hash ncm item merc-conf)))
            btr mtr) (privk "sig" b)))
      (recv
        (sign
          (mconf (hash c m b n item cost (hash n (hash ncb bank-conf)))
            btr mtr) (privk "sig" m))))
    ((recv
       (enc n cost item merc-conf ncm (hash n (hash ncb bank-conf))
         (sign
           (order c m b cost
             (enc n cost account bank-conf ncb
               (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
           (privk "sig" c)) (pubk "enc" m)))
      (send
        (enc
          (payreq c m b (hash cost n) (hash ncm item merc-conf) mtr-0
            (cat
              (sign
                (order c m b cost
                  (enc n cost account bank-conf ncb
                    (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
                (privk "sig" c))
              (enc n cost account bank-conf ncb
                (hash n (hash ncm item merc-conf)) (pubk "enc" b))))
          (pubk "enc" b))))
    ((recv
       (enc n cost item merc-conf ncm (hash n (hash ncb bank-conf))
         (sign
           (order c m b cost
             (enc n cost account bank-conf ncb
               (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
           (privk "sig" c)) (pubk "enc" m)))
      (send
        (enc
          (payreq c m b (hash cost n) (hash ncm item merc-conf) mtr
            (cat
              (sign
                (order c m b cost
                  (enc n cost account bank-conf ncb
                    (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
                (privk "sig" c))
              (enc n cost account bank-conf ncb
                (hash n (hash ncm item merc-conf)) (pubk "enc" b))))
          (pubk "enc" b)))
      (recv
        (enc (hash ncb bank-conf)
          (sign
            (bconf
              (hash c m b n cost (hash n (hash ncm item merc-conf))) btr
              mtr) (privk "sig" b)) (pubk "enc" m)))
      (send
        (sign
          (bconf (hash c m b n cost (hash n (hash ncm item merc-conf)))
            btr mtr) (privk "sig" b)))))
  (label 30)
  (parent 26)
  (unrealized (1 2))
  (maps
    ((0 1 2)
      ((account account) (cost cost) (n n) (ncb ncb) (ncm ncm)
        (item item) (bank-conf bank-conf) (btr btr) (mtr mtr)
        (merc-conf merc-conf) (mtr-0 mtr-0) (btr-0 btr) (mtr-1 mtr)
        (c c) (m m) (b b))))
  (comment "1 in cohort - 1 not yet seen"))

(defskeleton minipay
  (vars (account acct) (cost amount) (n ncb ncm data) (item merchandise)
    (bank-conf btr mtr merc-conf mtr-0 btr-0 mtr-1 text) (c m b name))
  (defstrand bank 2 (merc-conf-decommit (hash ncm item merc-conf))
    (account account) (cost cost) (n n) (ncb ncb) (bank-conf bank-conf)
    (btr btr) (mtr mtr) (c c) (m m) (b b))
  (defstrand cust 3 (account account) (cost cost) (n n) (ncb ncb)
    (ncm ncm) (item item) (merc-conf merc-conf) (bank-conf bank-conf)
    (btr btr-0) (mtr mtr-1) (c c) (m m) (b b))
  (defstrand merc 2
    (for-bank
      (enc n cost account bank-conf ncb
        (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
    (bank-conf-commit (hash n (hash ncb bank-conf))) (cost cost) (n n)
    (ncm ncm) (item item) (merc-conf merc-conf) (mtr mtr-0) (c c) (m m)
    (b b))
  (defstrand bank 2 (merc-conf-decommit (hash ncm item merc-conf))
    (account account) (cost cost) (n n) (ncb ncb) (bank-conf bank-conf)
    (btr btr-0) (mtr mtr-1) (c c) (m m) (b b))
  (precedes ((1 0) (2 0)) ((2 1) (0 0)) ((2 1) (3 0)) ((3 1) (1 1)))
  (non-orig (privk "enc" m) (privk "sig" c) (privk "sig" m)
    (privk "sig" b))
  (uniq-orig n ncb ncm btr mtr-0 btr-0)
  (facts (neq ncm ncb) (neq n ncm) (neq n ncb))
  (goals
    (forall
      ((account acct) (cost amount) (n ncb ncm data) (item merchandise)
        (bank-conf btr mtr merc-conf mtr-0 btr-0 mtr-1 text)
        (c m b name) (z z-0 z-1 strd))
      (implies
        (and (p "bank" z 2) (p "cust" z-0 3) (p "merc" z-1 2)
          (p "bank" "merc-conf-decommit" z (hash ncm item merc-conf))
          (p "bank" "account" z account) (p "bank" "cost" z cost)
          (p "bank" "n" z n) (p "bank" "ncb" z ncb)
          (p "bank" "bank-conf" z bank-conf) (p "bank" "btr" z btr)
          (p "bank" "mtr" z mtr) (p "bank" "c" z c) (p "bank" "m" z m)
          (p "bank" "b" z b) (p "cust" "account" z-0 account)
          (p "cust" "cost" z-0 cost) (p "cust" "n" z-0 n)
          (p "cust" "ncb" z-0 ncb) (p "cust" "ncm" z-0 ncm)
          (p "cust" "item" z-0 item)
          (p "cust" "merc-conf" z-0 merc-conf)
          (p "cust" "bank-conf" z-0 bank-conf)
          (p "cust" "btr" z-0 btr-0) (p "cust" "mtr" z-0 mtr-1)
          (p "cust" "c" z-0 c) (p "cust" "m" z-0 m) (p "cust" "b" z-0 b)
          (p "merc" "for-bank" z-1
            (enc n cost account bank-conf ncb
              (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
          (p "merc" "bank-conf-commit" z-1
            (hash n (hash ncb bank-conf))) (p "merc" "cost" z-1 cost)
          (p "merc" "n" z-1 n) (p "merc" "ncm" z-1 ncm)
          (p "merc" "item" z-1 item)
          (p "merc" "merc-conf" z-1 merc-conf)
          (p "merc" "mtr" z-1 mtr-0) (p "merc" "c" z-1 c)
          (p "merc" "m" z-1 m) (p "merc" "b" z-1 b) (prec z-0 0 z-1 0)
          (prec z-1 1 z 0) (non (privk "enc" m)) (non (privk "sig" c))
          (non (privk "sig" m)) (non (privk "sig" b)) (uniq-at btr z 1)
          (uniq-at mtr-0 z-1 1) (uniq-at ncm z-0 0) (uniq-at n z-0 0)
          (uniq-at ncb z-0 0) (fact neq n ncb) (fact neq n ncm)
          (fact neq ncm ncb))
        (or
          (and (= mtr-0 mtr) (= btr-0 btr) (= mtr-1 mtr)
            (p "merc" z-1 5) (p "cust" "btr" z-0 btr)
            (p "cust" "mtr" z-0 mtr)
            (p "merc" "bank-conf-decommit" z-1 (hash ncb bank-conf))
            (p "merc" "btr" z-1 btr) (p "merc" "mtr" z-1 mtr)
            (prec z 1 z-1 2) (prec z-1 3 z-0 1) (prec z-1 4 z-0 2)
            (uniq-at mtr z-1 1))
          (exists ((z-2 strd))
            (and (= btr-0 btr) (= mtr-1 mtr) (p "merc" z-2 5)
              (p "cust" "btr" z-0 btr) (p "cust" "mtr" z-0 mtr)
              (p "merc" "for-bank" z-2
                (enc n cost account bank-conf ncb
                  (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
              (p "merc" "bank-conf-commit" z-2
                (hash n (hash ncb bank-conf)))
              (p "merc" "bank-conf-decommit" z-2 (hash ncb bank-conf))
              (p "merc" "cost" z-2 cost) (p "merc" "n" z-2 n)
              (p "merc" "ncm" z-2 ncm) (p "merc" "item" z-2 item)
              (p "merc" "merc-conf" z-2 merc-conf)
              (p "merc" "btr" z-2 btr) (p "merc" "mtr" z-2 mtr)
              (p "merc" "c" z-2 c) (p "merc" "m" z-2 m)
              (p "merc" "b" z-2 b) (prec z 1 z-2 2) (prec z-0 0 z-2 0)
              (prec z-2 1 z 0) (prec z-2 3 z-0 1) (prec z-2 4 z-0 2)
              (uniq-at mtr z-2 1)))
          (exists ((z-2 strd))
            (and (= mtr-1 mtr-0) (p "bank" z-2 2) (p "merc" z-1 5)
              (p "cust" "mtr" z-0 mtr-0)
              (p "bank" "merc-conf-decommit" z-2
                (hash ncm item merc-conf))
              (p "bank" "account" z-2 account)
              (p "bank" "cost" z-2 cost) (p "bank" "n" z-2 n)
              (p "bank" "ncb" z-2 ncb)
              (p "bank" "bank-conf" z-2 bank-conf)
              (p "bank" "btr" z-2 btr-0) (p "bank" "mtr" z-2 mtr-0)
              (p "bank" "c" z-2 c) (p "bank" "m" z-2 m)
              (p "bank" "b" z-2 b)
              (p "merc" "bank-conf-decommit" z-1 (hash ncb bank-conf))
              (p "merc" "btr" z-1 btr-0) (prec z-2 1 z-1 2)
              (prec z-1 1 z-2 0) (prec z-1 3 z-0 1) (prec z-1 4 z-0 2)
              (uniq-at btr-0 z-2 1)))
          (exists ((z-2 z-3 strd))
            (and (p "bank" z-2 2) (p "merc" z-3 5)
              (p "bank" "merc-conf-decommit" z-2
                (hash ncm item merc-conf))
              (p "bank" "account" z-2 account)
              (p "bank" "cost" z-2 cost) (p "bank" "n" z-2 n)
              (p "bank" "ncb" z-2 ncb)
              (p "bank" "bank-conf" z-2 bank-conf)
              (p "bank" "btr" z-2 btr-0) (p "bank" "mtr" z-2 mtr-1)
              (p "bank" "c" z-2 c) (p "bank" "m" z-2 m)
              (p "bank" "b" z-2 b)
              (p "merc" "for-bank" z-3
                (enc n cost account bank-conf ncb
                  (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
              (p "merc" "bank-conf-commit" z-3
                (hash n (hash ncb bank-conf)))
              (p "merc" "bank-conf-decommit" z-3 (hash ncb bank-conf))
              (p "merc" "cost" z-3 cost) (p "merc" "n" z-3 n)
              (p "merc" "ncm" z-3 ncm) (p "merc" "item" z-3 item)
              (p "merc" "merc-conf" z-3 merc-conf)
              (p "merc" "btr" z-3 btr-0) (p "merc" "mtr" z-3 mtr-1)
              (p "merc" "c" z-3 c) (p "merc" "m" z-3 m)
              (p "merc" "b" z-3 b) (prec z-0 0 z-3 0) (prec z-2 1 z-3 2)
              (prec z-3 1 z-2 0) (prec z-3 3 z-0 1) (prec z-3 4 z-0 2)
              (uniq-at mtr-1 z-3 1) (uniq-at btr-0 z-2 1)))))))
  (operation encryption-test (displaced 4 1 cust 1)
    (sign
      (order c m b cost
        (enc n cost account-0 bank-conf-0 ncb-0
          (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
      (privk "sig" c)) (3 0))
  (strand-map 0 1 2 3)
  (traces
    ((recv
       (enc
         (payreq c m b (hash cost n) (hash ncm item merc-conf) mtr
           (cat
             (sign
               (order c m b cost
                 (enc n cost account bank-conf ncb
                   (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
               (privk "sig" c))
             (enc n cost account bank-conf ncb
               (hash n (hash ncm item merc-conf)) (pubk "enc" b))))
         (pubk "enc" b)))
      (send
        (enc (hash ncb bank-conf)
          (sign
            (bconf
              (hash c m b n cost (hash n (hash ncm item merc-conf))) btr
              mtr) (privk "sig" b)) (pubk "enc" m))))
    ((send
       (enc n cost item merc-conf ncm (hash n (hash ncb bank-conf))
         (sign
           (order c m b cost
             (enc n cost account bank-conf ncb
               (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
           (privk "sig" c)) (pubk "enc" m)))
      (recv
        (sign
          (bconf (hash c m b n cost (hash n (hash ncm item merc-conf)))
            btr-0 mtr-1) (privk "sig" b)))
      (recv
        (sign
          (mconf (hash c m b n item cost (hash n (hash ncb bank-conf)))
            btr-0 mtr-1) (privk "sig" m))))
    ((recv
       (enc n cost item merc-conf ncm (hash n (hash ncb bank-conf))
         (sign
           (order c m b cost
             (enc n cost account bank-conf ncb
               (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
           (privk "sig" c)) (pubk "enc" m)))
      (send
        (enc
          (payreq c m b (hash cost n) (hash ncm item merc-conf) mtr-0
            (cat
              (sign
                (order c m b cost
                  (enc n cost account bank-conf ncb
                    (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
                (privk "sig" c))
              (enc n cost account bank-conf ncb
                (hash n (hash ncm item merc-conf)) (pubk "enc" b))))
          (pubk "enc" b))))
    ((recv
       (enc
         (payreq c m b (hash cost n) (hash ncm item merc-conf) mtr-1
           (cat
             (sign
               (order c m b cost
                 (enc n cost account bank-conf ncb
                   (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
               (privk "sig" c))
             (enc n cost account bank-conf ncb
               (hash n (hash ncm item merc-conf)) (pubk "enc" b))))
         (pubk "enc" b)))
      (send
        (enc (hash ncb bank-conf)
          (sign
            (bconf
              (hash c m b n cost (hash n (hash ncm item merc-conf)))
              btr-0 mtr-1) (privk "sig" b)) (pubk "enc" m)))))
  (label 31)
  (parent 27)
  (unrealized (1 1) (1 2))
  (maps
    ((0 1 2)
      ((account account) (cost cost) (n n) (ncb ncb) (ncm ncm)
        (item item) (bank-conf bank-conf) (btr btr) (mtr mtr)
        (merc-conf merc-conf) (mtr-0 mtr-0) (btr-0 btr-0) (mtr-1 mtr-1)
        (c c) (m m) (b b))))
  (comment "2 in cohort - 2 not yet seen"))

(defskeleton minipay
  (vars (account acct) (cost amount) (n ncb ncm data) (item merchandise)
    (bank-conf btr mtr merc-conf mtr-0 btr-0 mtr-1 mtr-2 text)
    (c m b name))
  (defstrand bank 2 (merc-conf-decommit (hash ncm item merc-conf))
    (account account) (cost cost) (n n) (ncb ncb) (bank-conf bank-conf)
    (btr btr) (mtr mtr) (c c) (m m) (b b))
  (defstrand cust 3 (account account) (cost cost) (n n) (ncb ncb)
    (ncm ncm) (item item) (merc-conf merc-conf) (bank-conf bank-conf)
    (btr btr-0) (mtr mtr-1) (c c) (m m) (b b))
  (defstrand merc 2
    (for-bank
      (enc n cost account bank-conf ncb
        (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
    (bank-conf-commit (hash n (hash ncb bank-conf))) (cost cost) (n n)
    (ncm ncm) (item item) (merc-conf merc-conf) (mtr mtr-0) (c c) (m m)
    (b b))
  (defstrand bank 2 (merc-conf-decommit (hash ncm item merc-conf))
    (account account) (cost cost) (n n) (ncb ncb) (bank-conf bank-conf)
    (btr btr-0) (mtr mtr-1) (c c) (m m) (b b))
  (defstrand merc 2
    (for-bank
      (enc n cost account bank-conf ncb
        (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
    (bank-conf-commit (hash n (hash ncb bank-conf))) (cost cost) (n n)
    (ncm ncm) (item item) (merc-conf merc-conf) (mtr mtr-2) (c c) (m m)
    (b b))
  (precedes ((1 0) (2 0)) ((1 0) (4 0)) ((2 1) (0 0)) ((3 1) (1 1))
    ((4 1) (3 0)))
  (non-orig (privk "enc" m) (privk "sig" c) (privk "sig" m)
    (privk "sig" b))
  (uniq-orig n ncb ncm btr mtr-0 btr-0 mtr-2)
  (facts (neq ncm ncb) (neq n ncm) (neq n ncb))
  (goals
    (forall
      ((account acct) (cost amount) (n ncb ncm data) (item merchandise)
        (bank-conf btr mtr merc-conf mtr-0 btr-0 mtr-1 text)
        (c m b name) (z z-0 z-1 strd))
      (implies
        (and (p "bank" z 2) (p "cust" z-0 3) (p "merc" z-1 2)
          (p "bank" "merc-conf-decommit" z (hash ncm item merc-conf))
          (p "bank" "account" z account) (p "bank" "cost" z cost)
          (p "bank" "n" z n) (p "bank" "ncb" z ncb)
          (p "bank" "bank-conf" z bank-conf) (p "bank" "btr" z btr)
          (p "bank" "mtr" z mtr) (p "bank" "c" z c) (p "bank" "m" z m)
          (p "bank" "b" z b) (p "cust" "account" z-0 account)
          (p "cust" "cost" z-0 cost) (p "cust" "n" z-0 n)
          (p "cust" "ncb" z-0 ncb) (p "cust" "ncm" z-0 ncm)
          (p "cust" "item" z-0 item)
          (p "cust" "merc-conf" z-0 merc-conf)
          (p "cust" "bank-conf" z-0 bank-conf)
          (p "cust" "btr" z-0 btr-0) (p "cust" "mtr" z-0 mtr-1)
          (p "cust" "c" z-0 c) (p "cust" "m" z-0 m) (p "cust" "b" z-0 b)
          (p "merc" "for-bank" z-1
            (enc n cost account bank-conf ncb
              (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
          (p "merc" "bank-conf-commit" z-1
            (hash n (hash ncb bank-conf))) (p "merc" "cost" z-1 cost)
          (p "merc" "n" z-1 n) (p "merc" "ncm" z-1 ncm)
          (p "merc" "item" z-1 item)
          (p "merc" "merc-conf" z-1 merc-conf)
          (p "merc" "mtr" z-1 mtr-0) (p "merc" "c" z-1 c)
          (p "merc" "m" z-1 m) (p "merc" "b" z-1 b) (prec z-0 0 z-1 0)
          (prec z-1 1 z 0) (non (privk "enc" m)) (non (privk "sig" c))
          (non (privk "sig" m)) (non (privk "sig" b)) (uniq-at btr z 1)
          (uniq-at mtr-0 z-1 1) (uniq-at ncm z-0 0) (uniq-at n z-0 0)
          (uniq-at ncb z-0 0) (fact neq n ncb) (fact neq n ncm)
          (fact neq ncm ncb))
        (or
          (and (= mtr-0 mtr) (= btr-0 btr) (= mtr-1 mtr)
            (p "merc" z-1 5) (p "cust" "btr" z-0 btr)
            (p "cust" "mtr" z-0 mtr)
            (p "merc" "bank-conf-decommit" z-1 (hash ncb bank-conf))
            (p "merc" "btr" z-1 btr) (p "merc" "mtr" z-1 mtr)
            (prec z 1 z-1 2) (prec z-1 3 z-0 1) (prec z-1 4 z-0 2)
            (uniq-at mtr z-1 1))
          (exists ((z-2 strd))
            (and (= btr-0 btr) (= mtr-1 mtr) (p "merc" z-2 5)
              (p "cust" "btr" z-0 btr) (p "cust" "mtr" z-0 mtr)
              (p "merc" "for-bank" z-2
                (enc n cost account bank-conf ncb
                  (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
              (p "merc" "bank-conf-commit" z-2
                (hash n (hash ncb bank-conf)))
              (p "merc" "bank-conf-decommit" z-2 (hash ncb bank-conf))
              (p "merc" "cost" z-2 cost) (p "merc" "n" z-2 n)
              (p "merc" "ncm" z-2 ncm) (p "merc" "item" z-2 item)
              (p "merc" "merc-conf" z-2 merc-conf)
              (p "merc" "btr" z-2 btr) (p "merc" "mtr" z-2 mtr)
              (p "merc" "c" z-2 c) (p "merc" "m" z-2 m)
              (p "merc" "b" z-2 b) (prec z 1 z-2 2) (prec z-0 0 z-2 0)
              (prec z-2 1 z 0) (prec z-2 3 z-0 1) (prec z-2 4 z-0 2)
              (uniq-at mtr z-2 1)))
          (exists ((z-2 strd))
            (and (= mtr-1 mtr-0) (p "bank" z-2 2) (p "merc" z-1 5)
              (p "cust" "mtr" z-0 mtr-0)
              (p "bank" "merc-conf-decommit" z-2
                (hash ncm item merc-conf))
              (p "bank" "account" z-2 account)
              (p "bank" "cost" z-2 cost) (p "bank" "n" z-2 n)
              (p "bank" "ncb" z-2 ncb)
              (p "bank" "bank-conf" z-2 bank-conf)
              (p "bank" "btr" z-2 btr-0) (p "bank" "mtr" z-2 mtr-0)
              (p "bank" "c" z-2 c) (p "bank" "m" z-2 m)
              (p "bank" "b" z-2 b)
              (p "merc" "bank-conf-decommit" z-1 (hash ncb bank-conf))
              (p "merc" "btr" z-1 btr-0) (prec z-2 1 z-1 2)
              (prec z-1 1 z-2 0) (prec z-1 3 z-0 1) (prec z-1 4 z-0 2)
              (uniq-at btr-0 z-2 1)))
          (exists ((z-2 z-3 strd))
            (and (p "bank" z-2 2) (p "merc" z-3 5)
              (p "bank" "merc-conf-decommit" z-2
                (hash ncm item merc-conf))
              (p "bank" "account" z-2 account)
              (p "bank" "cost" z-2 cost) (p "bank" "n" z-2 n)
              (p "bank" "ncb" z-2 ncb)
              (p "bank" "bank-conf" z-2 bank-conf)
              (p "bank" "btr" z-2 btr-0) (p "bank" "mtr" z-2 mtr-1)
              (p "bank" "c" z-2 c) (p "bank" "m" z-2 m)
              (p "bank" "b" z-2 b)
              (p "merc" "for-bank" z-3
                (enc n cost account bank-conf ncb
                  (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
              (p "merc" "bank-conf-commit" z-3
                (hash n (hash ncb bank-conf)))
              (p "merc" "bank-conf-decommit" z-3 (hash ncb bank-conf))
              (p "merc" "cost" z-3 cost) (p "merc" "n" z-3 n)
              (p "merc" "ncm" z-3 ncm) (p "merc" "item" z-3 item)
              (p "merc" "merc-conf" z-3 merc-conf)
              (p "merc" "btr" z-3 btr-0) (p "merc" "mtr" z-3 mtr-1)
              (p "merc" "c" z-3 c) (p "merc" "m" z-3 m)
              (p "merc" "b" z-3 b) (prec z-0 0 z-3 0) (prec z-2 1 z-3 2)
              (prec z-3 1 z-2 0) (prec z-3 3 z-0 1) (prec z-3 4 z-0 2)
              (uniq-at mtr-1 z-3 1) (uniq-at btr-0 z-2 1)))))))
  (operation encryption-test (displaced 5 1 cust 1)
    (sign
      (order c m b cost
        (enc n cost account-0 bank-conf-0 ncb-0
          (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
      (privk "sig" c)) (3 0))
  (strand-map 0 1 2 3 4)
  (traces
    ((recv
       (enc
         (payreq c m b (hash cost n) (hash ncm item merc-conf) mtr
           (cat
             (sign
               (order c m b cost
                 (enc n cost account bank-conf ncb
                   (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
               (privk "sig" c))
             (enc n cost account bank-conf ncb
               (hash n (hash ncm item merc-conf)) (pubk "enc" b))))
         (pubk "enc" b)))
      (send
        (enc (hash ncb bank-conf)
          (sign
            (bconf
              (hash c m b n cost (hash n (hash ncm item merc-conf))) btr
              mtr) (privk "sig" b)) (pubk "enc" m))))
    ((send
       (enc n cost item merc-conf ncm (hash n (hash ncb bank-conf))
         (sign
           (order c m b cost
             (enc n cost account bank-conf ncb
               (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
           (privk "sig" c)) (pubk "enc" m)))
      (recv
        (sign
          (bconf (hash c m b n cost (hash n (hash ncm item merc-conf)))
            btr-0 mtr-1) (privk "sig" b)))
      (recv
        (sign
          (mconf (hash c m b n item cost (hash n (hash ncb bank-conf)))
            btr-0 mtr-1) (privk "sig" m))))
    ((recv
       (enc n cost item merc-conf ncm (hash n (hash ncb bank-conf))
         (sign
           (order c m b cost
             (enc n cost account bank-conf ncb
               (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
           (privk "sig" c)) (pubk "enc" m)))
      (send
        (enc
          (payreq c m b (hash cost n) (hash ncm item merc-conf) mtr-0
            (cat
              (sign
                (order c m b cost
                  (enc n cost account bank-conf ncb
                    (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
                (privk "sig" c))
              (enc n cost account bank-conf ncb
                (hash n (hash ncm item merc-conf)) (pubk "enc" b))))
          (pubk "enc" b))))
    ((recv
       (enc
         (payreq c m b (hash cost n) (hash ncm item merc-conf) mtr-1
           (cat
             (sign
               (order c m b cost
                 (enc n cost account bank-conf ncb
                   (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
               (privk "sig" c))
             (enc n cost account bank-conf ncb
               (hash n (hash ncm item merc-conf)) (pubk "enc" b))))
         (pubk "enc" b)))
      (send
        (enc (hash ncb bank-conf)
          (sign
            (bconf
              (hash c m b n cost (hash n (hash ncm item merc-conf)))
              btr-0 mtr-1) (privk "sig" b)) (pubk "enc" m))))
    ((recv
       (enc n cost item merc-conf ncm (hash n (hash ncb bank-conf))
         (sign
           (order c m b cost
             (enc n cost account bank-conf ncb
               (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
           (privk "sig" c)) (pubk "enc" m)))
      (send
        (enc
          (payreq c m b (hash cost n) (hash ncm item merc-conf) mtr-2
            (cat
              (sign
                (order c m b cost
                  (enc n cost account bank-conf ncb
                    (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
                (privk "sig" c))
              (enc n cost account bank-conf ncb
                (hash n (hash ncm item merc-conf)) (pubk "enc" b))))
          (pubk "enc" b)))))
  (label 32)
  (parent 28)
  (unrealized (1 1) (1 2))
  (maps
    ((0 1 2)
      ((account account) (cost cost) (n n) (ncb ncb) (ncm ncm)
        (item item) (bank-conf bank-conf) (btr btr) (mtr mtr)
        (merc-conf merc-conf) (mtr-0 mtr-0) (btr-0 btr-0) (mtr-1 mtr-1)
        (c c) (m m) (b b))))
  (comment "3 in cohort - 3 not yet seen"))

(defskeleton minipay
  (vars (account acct) (cost amount) (n ncb ncm data) (item merchandise)
    (bank-conf btr mtr mtr-0 merc-conf text) (c m b name))
  (defstrand bank 2 (merc-conf-decommit (hash ncm item merc-conf))
    (account account) (cost cost) (n n) (ncb ncb) (bank-conf bank-conf)
    (btr btr) (mtr mtr) (c c) (m m) (b b))
  (defstrand cust 3 (account account) (cost cost) (n n) (ncb ncb)
    (ncm ncm) (item item) (merc-conf merc-conf) (bank-conf bank-conf)
    (btr btr) (mtr mtr) (c c) (m m) (b b))
  (defstrand merc 2
    (for-bank
      (enc n cost account bank-conf ncb
        (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
    (bank-conf-commit (hash n (hash ncb bank-conf))) (cost cost) (n n)
    (ncm ncm) (item item) (merc-conf merc-conf) (mtr mtr-0) (c c) (m m)
    (b b))
  (defstrand merc 5
    (for-bank
      (enc n cost account bank-conf ncb
        (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
    (bank-conf-commit (hash n (hash ncb bank-conf)))
    (bank-conf-decommit (hash ncb bank-conf)) (cost cost) (n n)
    (ncm ncm) (item item) (merc-conf merc-conf) (btr btr) (mtr mtr)
    (c c) (m m) (b b))
  (precedes ((0 1) (3 2)) ((1 0) (2 0)) ((1 0) (3 0)) ((2 1) (0 0))
    ((3 1) (0 0)) ((3 3) (1 1)) ((3 4) (1 2)))
  (non-orig (privk "enc" m) (privk "sig" c) (privk "sig" m)
    (privk "sig" b))
  (uniq-orig n ncb ncm btr mtr mtr-0)
  (facts (neq ncm ncb) (neq n ncm) (neq n ncb))
  (goals
    (forall
      ((account acct) (cost amount) (n ncb ncm data) (item merchandise)
        (bank-conf btr mtr merc-conf mtr-0 btr-0 mtr-1 text)
        (c m b name) (z z-0 z-1 strd))
      (implies
        (and (p "bank" z 2) (p "cust" z-0 3) (p "merc" z-1 2)
          (p "bank" "merc-conf-decommit" z (hash ncm item merc-conf))
          (p "bank" "account" z account) (p "bank" "cost" z cost)
          (p "bank" "n" z n) (p "bank" "ncb" z ncb)
          (p "bank" "bank-conf" z bank-conf) (p "bank" "btr" z btr)
          (p "bank" "mtr" z mtr) (p "bank" "c" z c) (p "bank" "m" z m)
          (p "bank" "b" z b) (p "cust" "account" z-0 account)
          (p "cust" "cost" z-0 cost) (p "cust" "n" z-0 n)
          (p "cust" "ncb" z-0 ncb) (p "cust" "ncm" z-0 ncm)
          (p "cust" "item" z-0 item)
          (p "cust" "merc-conf" z-0 merc-conf)
          (p "cust" "bank-conf" z-0 bank-conf)
          (p "cust" "btr" z-0 btr-0) (p "cust" "mtr" z-0 mtr-1)
          (p "cust" "c" z-0 c) (p "cust" "m" z-0 m) (p "cust" "b" z-0 b)
          (p "merc" "for-bank" z-1
            (enc n cost account bank-conf ncb
              (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
          (p "merc" "bank-conf-commit" z-1
            (hash n (hash ncb bank-conf))) (p "merc" "cost" z-1 cost)
          (p "merc" "n" z-1 n) (p "merc" "ncm" z-1 ncm)
          (p "merc" "item" z-1 item)
          (p "merc" "merc-conf" z-1 merc-conf)
          (p "merc" "mtr" z-1 mtr-0) (p "merc" "c" z-1 c)
          (p "merc" "m" z-1 m) (p "merc" "b" z-1 b) (prec z-0 0 z-1 0)
          (prec z-1 1 z 0) (non (privk "enc" m)) (non (privk "sig" c))
          (non (privk "sig" m)) (non (privk "sig" b)) (uniq-at btr z 1)
          (uniq-at mtr-0 z-1 1) (uniq-at ncm z-0 0) (uniq-at n z-0 0)
          (uniq-at ncb z-0 0) (fact neq n ncb) (fact neq n ncm)
          (fact neq ncm ncb))
        (or
          (and (= mtr-0 mtr) (= btr-0 btr) (= mtr-1 mtr)
            (p "merc" z-1 5) (p "cust" "btr" z-0 btr)
            (p "cust" "mtr" z-0 mtr)
            (p "merc" "bank-conf-decommit" z-1 (hash ncb bank-conf))
            (p "merc" "btr" z-1 btr) (p "merc" "mtr" z-1 mtr)
            (prec z 1 z-1 2) (prec z-1 3 z-0 1) (prec z-1 4 z-0 2)
            (uniq-at mtr z-1 1))
          (exists ((z-2 strd))
            (and (= btr-0 btr) (= mtr-1 mtr) (p "merc" z-2 5)
              (p "cust" "btr" z-0 btr) (p "cust" "mtr" z-0 mtr)
              (p "merc" "for-bank" z-2
                (enc n cost account bank-conf ncb
                  (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
              (p "merc" "bank-conf-commit" z-2
                (hash n (hash ncb bank-conf)))
              (p "merc" "bank-conf-decommit" z-2 (hash ncb bank-conf))
              (p "merc" "cost" z-2 cost) (p "merc" "n" z-2 n)
              (p "merc" "ncm" z-2 ncm) (p "merc" "item" z-2 item)
              (p "merc" "merc-conf" z-2 merc-conf)
              (p "merc" "btr" z-2 btr) (p "merc" "mtr" z-2 mtr)
              (p "merc" "c" z-2 c) (p "merc" "m" z-2 m)
              (p "merc" "b" z-2 b) (prec z 1 z-2 2) (prec z-0 0 z-2 0)
              (prec z-2 1 z 0) (prec z-2 3 z-0 1) (prec z-2 4 z-0 2)
              (uniq-at mtr z-2 1)))
          (exists ((z-2 strd))
            (and (= mtr-1 mtr-0) (p "bank" z-2 2) (p "merc" z-1 5)
              (p "cust" "mtr" z-0 mtr-0)
              (p "bank" "merc-conf-decommit" z-2
                (hash ncm item merc-conf))
              (p "bank" "account" z-2 account)
              (p "bank" "cost" z-2 cost) (p "bank" "n" z-2 n)
              (p "bank" "ncb" z-2 ncb)
              (p "bank" "bank-conf" z-2 bank-conf)
              (p "bank" "btr" z-2 btr-0) (p "bank" "mtr" z-2 mtr-0)
              (p "bank" "c" z-2 c) (p "bank" "m" z-2 m)
              (p "bank" "b" z-2 b)
              (p "merc" "bank-conf-decommit" z-1 (hash ncb bank-conf))
              (p "merc" "btr" z-1 btr-0) (prec z-2 1 z-1 2)
              (prec z-1 1 z-2 0) (prec z-1 3 z-0 1) (prec z-1 4 z-0 2)
              (uniq-at btr-0 z-2 1)))
          (exists ((z-2 z-3 strd))
            (and (p "bank" z-2 2) (p "merc" z-3 5)
              (p "bank" "merc-conf-decommit" z-2
                (hash ncm item merc-conf))
              (p "bank" "account" z-2 account)
              (p "bank" "cost" z-2 cost) (p "bank" "n" z-2 n)
              (p "bank" "ncb" z-2 ncb)
              (p "bank" "bank-conf" z-2 bank-conf)
              (p "bank" "btr" z-2 btr-0) (p "bank" "mtr" z-2 mtr-1)
              (p "bank" "c" z-2 c) (p "bank" "m" z-2 m)
              (p "bank" "b" z-2 b)
              (p "merc" "for-bank" z-3
                (enc n cost account bank-conf ncb
                  (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
              (p "merc" "bank-conf-commit" z-3
                (hash n (hash ncb bank-conf)))
              (p "merc" "bank-conf-decommit" z-3 (hash ncb bank-conf))
              (p "merc" "cost" z-3 cost) (p "merc" "n" z-3 n)
              (p "merc" "ncm" z-3 ncm) (p "merc" "item" z-3 item)
              (p "merc" "merc-conf" z-3 merc-conf)
              (p "merc" "btr" z-3 btr-0) (p "merc" "mtr" z-3 mtr-1)
              (p "merc" "c" z-3 c) (p "merc" "m" z-3 m)
              (p "merc" "b" z-3 b) (prec z-0 0 z-3 0) (prec z-2 1 z-3 2)
              (prec z-3 1 z-2 0) (prec z-3 3 z-0 1) (prec z-3 4 z-0 2)
              (uniq-at mtr-1 z-3 1) (uniq-at btr-0 z-2 1)))))))
  (operation encryption-test (displaced 3 4 merc 5)
    (sign
      (mconf (hash c m b n item cost (hash n (hash ncb bank-conf))) btr
        mtr) (privk "sig" m)) (1 2))
  (strand-map 0 1 2 3)
  (traces
    ((recv
       (enc
         (payreq c m b (hash cost n) (hash ncm item merc-conf) mtr
           (cat
             (sign
               (order c m b cost
                 (enc n cost account bank-conf ncb
                   (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
               (privk "sig" c))
             (enc n cost account bank-conf ncb
               (hash n (hash ncm item merc-conf)) (pubk "enc" b))))
         (pubk "enc" b)))
      (send
        (enc (hash ncb bank-conf)
          (sign
            (bconf
              (hash c m b n cost (hash n (hash ncm item merc-conf))) btr
              mtr) (privk "sig" b)) (pubk "enc" m))))
    ((send
       (enc n cost item merc-conf ncm (hash n (hash ncb bank-conf))
         (sign
           (order c m b cost
             (enc n cost account bank-conf ncb
               (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
           (privk "sig" c)) (pubk "enc" m)))
      (recv
        (sign
          (bconf (hash c m b n cost (hash n (hash ncm item merc-conf)))
            btr mtr) (privk "sig" b)))
      (recv
        (sign
          (mconf (hash c m b n item cost (hash n (hash ncb bank-conf)))
            btr mtr) (privk "sig" m))))
    ((recv
       (enc n cost item merc-conf ncm (hash n (hash ncb bank-conf))
         (sign
           (order c m b cost
             (enc n cost account bank-conf ncb
               (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
           (privk "sig" c)) (pubk "enc" m)))
      (send
        (enc
          (payreq c m b (hash cost n) (hash ncm item merc-conf) mtr-0
            (cat
              (sign
                (order c m b cost
                  (enc n cost account bank-conf ncb
                    (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
                (privk "sig" c))
              (enc n cost account bank-conf ncb
                (hash n (hash ncm item merc-conf)) (pubk "enc" b))))
          (pubk "enc" b))))
    ((recv
       (enc n cost item merc-conf ncm (hash n (hash ncb bank-conf))
         (sign
           (order c m b cost
             (enc n cost account bank-conf ncb
               (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
           (privk "sig" c)) (pubk "enc" m)))
      (send
        (enc
          (payreq c m b (hash cost n) (hash ncm item merc-conf) mtr
            (cat
              (sign
                (order c m b cost
                  (enc n cost account bank-conf ncb
                    (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
                (privk "sig" c))
              (enc n cost account bank-conf ncb
                (hash n (hash ncm item merc-conf)) (pubk "enc" b))))
          (pubk "enc" b)))
      (recv
        (enc (hash ncb bank-conf)
          (sign
            (bconf
              (hash c m b n cost (hash n (hash ncm item merc-conf))) btr
              mtr) (privk "sig" b)) (pubk "enc" m)))
      (send
        (sign
          (bconf (hash c m b n cost (hash n (hash ncm item merc-conf)))
            btr mtr) (privk "sig" b)))
      (send
        (sign
          (mconf (hash c m b n item cost (hash n (hash ncb bank-conf)))
            btr mtr) (privk "sig" m)))))
  (label 33)
  (parent 30)
  (realized)
  (shape)
  (satisfies yes)
  (maps
    ((0 1 2)
      ((account account) (cost cost) (n n) (ncb ncb) (ncm ncm)
        (item item) (bank-conf bank-conf) (btr btr) (mtr mtr)
        (merc-conf merc-conf) (mtr-0 mtr-0) (btr-0 btr) (mtr-1 mtr)
        (c c) (m m) (b b))))
  (origs (mtr (3 1)) (btr (0 1)) (ncb (1 0)) (n (1 0)) (ncm (1 0))
    (mtr-0 (2 1))))

(defskeleton minipay
  (vars (account acct) (cost amount) (n ncb ncm data) (item merchandise)
    (bank-conf btr mtr merc-conf btr-0 mtr-0 text) (c m b name))
  (defstrand bank 2 (merc-conf-decommit (hash ncm item merc-conf))
    (account account) (cost cost) (n n) (ncb ncb) (bank-conf bank-conf)
    (btr btr) (mtr mtr) (c c) (m m) (b b))
  (defstrand cust 3 (account account) (cost cost) (n n) (ncb ncb)
    (ncm ncm) (item item) (merc-conf merc-conf) (bank-conf bank-conf)
    (btr btr-0) (mtr mtr-0) (c c) (m m) (b b))
  (defstrand bank 2 (merc-conf-decommit (hash ncm item merc-conf))
    (account account) (cost cost) (n n) (ncb ncb) (bank-conf bank-conf)
    (btr btr-0) (mtr mtr-0) (c c) (m m) (b b))
  (defstrand merc 4
    (for-bank
      (enc n cost account bank-conf ncb
        (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
    (bank-conf-commit (hash n (hash ncb bank-conf)))
    (bank-conf-decommit (hash ncb bank-conf)) (cost cost) (n n)
    (ncm ncm) (item item) (merc-conf merc-conf) (btr btr-0) (mtr mtr-0)
    (c c) (m m) (b b))
  (precedes ((1 0) (3 0)) ((2 1) (3 2)) ((3 1) (0 0)) ((3 1) (2 0))
    ((3 3) (1 1)))
  (non-orig (privk "enc" m) (privk "sig" c) (privk "sig" m)
    (privk "sig" b))
  (uniq-orig n ncb ncm btr btr-0 mtr-0)
  (facts (neq ncm ncb) (neq n ncm) (neq n ncb))
  (goals
    (forall
      ((account acct) (cost amount) (n ncb ncm data) (item merchandise)
        (bank-conf btr mtr merc-conf mtr-0 btr-0 mtr-1 text)
        (c m b name) (z z-0 z-1 strd))
      (implies
        (and (p "bank" z 2) (p "cust" z-0 3) (p "merc" z-1 2)
          (p "bank" "merc-conf-decommit" z (hash ncm item merc-conf))
          (p "bank" "account" z account) (p "bank" "cost" z cost)
          (p "bank" "n" z n) (p "bank" "ncb" z ncb)
          (p "bank" "bank-conf" z bank-conf) (p "bank" "btr" z btr)
          (p "bank" "mtr" z mtr) (p "bank" "c" z c) (p "bank" "m" z m)
          (p "bank" "b" z b) (p "cust" "account" z-0 account)
          (p "cust" "cost" z-0 cost) (p "cust" "n" z-0 n)
          (p "cust" "ncb" z-0 ncb) (p "cust" "ncm" z-0 ncm)
          (p "cust" "item" z-0 item)
          (p "cust" "merc-conf" z-0 merc-conf)
          (p "cust" "bank-conf" z-0 bank-conf)
          (p "cust" "btr" z-0 btr-0) (p "cust" "mtr" z-0 mtr-1)
          (p "cust" "c" z-0 c) (p "cust" "m" z-0 m) (p "cust" "b" z-0 b)
          (p "merc" "for-bank" z-1
            (enc n cost account bank-conf ncb
              (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
          (p "merc" "bank-conf-commit" z-1
            (hash n (hash ncb bank-conf))) (p "merc" "cost" z-1 cost)
          (p "merc" "n" z-1 n) (p "merc" "ncm" z-1 ncm)
          (p "merc" "item" z-1 item)
          (p "merc" "merc-conf" z-1 merc-conf)
          (p "merc" "mtr" z-1 mtr-0) (p "merc" "c" z-1 c)
          (p "merc" "m" z-1 m) (p "merc" "b" z-1 b) (prec z-0 0 z-1 0)
          (prec z-1 1 z 0) (non (privk "enc" m)) (non (privk "sig" c))
          (non (privk "sig" m)) (non (privk "sig" b)) (uniq-at btr z 1)
          (uniq-at mtr-0 z-1 1) (uniq-at ncm z-0 0) (uniq-at n z-0 0)
          (uniq-at ncb z-0 0) (fact neq n ncb) (fact neq n ncm)
          (fact neq ncm ncb))
        (or
          (and (= mtr-0 mtr) (= btr-0 btr) (= mtr-1 mtr)
            (p "merc" z-1 5) (p "cust" "btr" z-0 btr)
            (p "cust" "mtr" z-0 mtr)
            (p "merc" "bank-conf-decommit" z-1 (hash ncb bank-conf))
            (p "merc" "btr" z-1 btr) (p "merc" "mtr" z-1 mtr)
            (prec z 1 z-1 2) (prec z-1 3 z-0 1) (prec z-1 4 z-0 2)
            (uniq-at mtr z-1 1))
          (exists ((z-2 strd))
            (and (= btr-0 btr) (= mtr-1 mtr) (p "merc" z-2 5)
              (p "cust" "btr" z-0 btr) (p "cust" "mtr" z-0 mtr)
              (p "merc" "for-bank" z-2
                (enc n cost account bank-conf ncb
                  (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
              (p "merc" "bank-conf-commit" z-2
                (hash n (hash ncb bank-conf)))
              (p "merc" "bank-conf-decommit" z-2 (hash ncb bank-conf))
              (p "merc" "cost" z-2 cost) (p "merc" "n" z-2 n)
              (p "merc" "ncm" z-2 ncm) (p "merc" "item" z-2 item)
              (p "merc" "merc-conf" z-2 merc-conf)
              (p "merc" "btr" z-2 btr) (p "merc" "mtr" z-2 mtr)
              (p "merc" "c" z-2 c) (p "merc" "m" z-2 m)
              (p "merc" "b" z-2 b) (prec z 1 z-2 2) (prec z-0 0 z-2 0)
              (prec z-2 1 z 0) (prec z-2 3 z-0 1) (prec z-2 4 z-0 2)
              (uniq-at mtr z-2 1)))
          (exists ((z-2 strd))
            (and (= mtr-1 mtr-0) (p "bank" z-2 2) (p "merc" z-1 5)
              (p "cust" "mtr" z-0 mtr-0)
              (p "bank" "merc-conf-decommit" z-2
                (hash ncm item merc-conf))
              (p "bank" "account" z-2 account)
              (p "bank" "cost" z-2 cost) (p "bank" "n" z-2 n)
              (p "bank" "ncb" z-2 ncb)
              (p "bank" "bank-conf" z-2 bank-conf)
              (p "bank" "btr" z-2 btr-0) (p "bank" "mtr" z-2 mtr-0)
              (p "bank" "c" z-2 c) (p "bank" "m" z-2 m)
              (p "bank" "b" z-2 b)
              (p "merc" "bank-conf-decommit" z-1 (hash ncb bank-conf))
              (p "merc" "btr" z-1 btr-0) (prec z-2 1 z-1 2)
              (prec z-1 1 z-2 0) (prec z-1 3 z-0 1) (prec z-1 4 z-0 2)
              (uniq-at btr-0 z-2 1)))
          (exists ((z-2 z-3 strd))
            (and (p "bank" z-2 2) (p "merc" z-3 5)
              (p "bank" "merc-conf-decommit" z-2
                (hash ncm item merc-conf))
              (p "bank" "account" z-2 account)
              (p "bank" "cost" z-2 cost) (p "bank" "n" z-2 n)
              (p "bank" "ncb" z-2 ncb)
              (p "bank" "bank-conf" z-2 bank-conf)
              (p "bank" "btr" z-2 btr-0) (p "bank" "mtr" z-2 mtr-1)
              (p "bank" "c" z-2 c) (p "bank" "m" z-2 m)
              (p "bank" "b" z-2 b)
              (p "merc" "for-bank" z-3
                (enc n cost account bank-conf ncb
                  (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
              (p "merc" "bank-conf-commit" z-3
                (hash n (hash ncb bank-conf)))
              (p "merc" "bank-conf-decommit" z-3 (hash ncb bank-conf))
              (p "merc" "cost" z-3 cost) (p "merc" "n" z-3 n)
              (p "merc" "ncm" z-3 ncm) (p "merc" "item" z-3 item)
              (p "merc" "merc-conf" z-3 merc-conf)
              (p "merc" "btr" z-3 btr-0) (p "merc" "mtr" z-3 mtr-1)
              (p "merc" "c" z-3 c) (p "merc" "m" z-3 m)
              (p "merc" "b" z-3 b) (prec z-0 0 z-3 0) (prec z-2 1 z-3 2)
              (prec z-3 1 z-2 0) (prec z-3 3 z-0 1) (prec z-3 4 z-0 2)
              (uniq-at mtr-1 z-3 1) (uniq-at btr-0 z-2 1)))))))
  (operation nonce-test (displaced 2 4 merc 4) btr-0 (1 1)
    (enc (hash ncb bank-conf)
      (sign
        (bconf (hash c m b n cost (hash n (hash ncm item merc-conf)))
          btr-0 mtr-0) (privk "sig" b)) (pubk "enc" m)))
  (strand-map 0 1 3 2)
  (traces
    ((recv
       (enc
         (payreq c m b (hash cost n) (hash ncm item merc-conf) mtr
           (cat
             (sign
               (order c m b cost
                 (enc n cost account bank-conf ncb
                   (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
               (privk "sig" c))
             (enc n cost account bank-conf ncb
               (hash n (hash ncm item merc-conf)) (pubk "enc" b))))
         (pubk "enc" b)))
      (send
        (enc (hash ncb bank-conf)
          (sign
            (bconf
              (hash c m b n cost (hash n (hash ncm item merc-conf))) btr
              mtr) (privk "sig" b)) (pubk "enc" m))))
    ((send
       (enc n cost item merc-conf ncm (hash n (hash ncb bank-conf))
         (sign
           (order c m b cost
             (enc n cost account bank-conf ncb
               (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
           (privk "sig" c)) (pubk "enc" m)))
      (recv
        (sign
          (bconf (hash c m b n cost (hash n (hash ncm item merc-conf)))
            btr-0 mtr-0) (privk "sig" b)))
      (recv
        (sign
          (mconf (hash c m b n item cost (hash n (hash ncb bank-conf)))
            btr-0 mtr-0) (privk "sig" m))))
    ((recv
       (enc
         (payreq c m b (hash cost n) (hash ncm item merc-conf) mtr-0
           (cat
             (sign
               (order c m b cost
                 (enc n cost account bank-conf ncb
                   (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
               (privk "sig" c))
             (enc n cost account bank-conf ncb
               (hash n (hash ncm item merc-conf)) (pubk "enc" b))))
         (pubk "enc" b)))
      (send
        (enc (hash ncb bank-conf)
          (sign
            (bconf
              (hash c m b n cost (hash n (hash ncm item merc-conf)))
              btr-0 mtr-0) (privk "sig" b)) (pubk "enc" m))))
    ((recv
       (enc n cost item merc-conf ncm (hash n (hash ncb bank-conf))
         (sign
           (order c m b cost
             (enc n cost account bank-conf ncb
               (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
           (privk "sig" c)) (pubk "enc" m)))
      (send
        (enc
          (payreq c m b (hash cost n) (hash ncm item merc-conf) mtr-0
            (cat
              (sign
                (order c m b cost
                  (enc n cost account bank-conf ncb
                    (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
                (privk "sig" c))
              (enc n cost account bank-conf ncb
                (hash n (hash ncm item merc-conf)) (pubk "enc" b))))
          (pubk "enc" b)))
      (recv
        (enc (hash ncb bank-conf)
          (sign
            (bconf
              (hash c m b n cost (hash n (hash ncm item merc-conf)))
              btr-0 mtr-0) (privk "sig" b)) (pubk "enc" m)))
      (send
        (sign
          (bconf (hash c m b n cost (hash n (hash ncm item merc-conf)))
            btr-0 mtr-0) (privk "sig" b)))))
  (label 34)
  (parent 31)
  (unrealized (1 2))
  (maps
    ((0 1 3)
      ((account account) (cost cost) (n n) (ncb ncb) (ncm ncm)
        (item item) (bank-conf bank-conf) (btr btr) (mtr mtr)
        (merc-conf merc-conf) (mtr-0 mtr-0) (btr-0 btr-0) (mtr-1 mtr-0)
        (c c) (m m) (b b))))
  (comment "1 in cohort - 1 not yet seen"))

(defskeleton minipay
  (vars (for-bank mesg) (account acct) (cost amount) (n ncb ncm data)
    (item merchandise)
    (bank-conf btr mtr merc-conf mtr-0 btr-0 mtr-1 text) (c m b name))
  (defstrand bank 2 (merc-conf-decommit (hash ncm item merc-conf))
    (account account) (cost cost) (n n) (ncb ncb) (bank-conf bank-conf)
    (btr btr) (mtr mtr) (c c) (m m) (b b))
  (defstrand cust 3 (account account) (cost cost) (n n) (ncb ncb)
    (ncm ncm) (item item) (merc-conf merc-conf) (bank-conf bank-conf)
    (btr btr-0) (mtr mtr-1) (c c) (m m) (b b))
  (defstrand merc 2
    (for-bank
      (enc n cost account bank-conf ncb
        (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
    (bank-conf-commit (hash n (hash ncb bank-conf))) (cost cost) (n n)
    (ncm ncm) (item item) (merc-conf merc-conf) (mtr mtr-0) (c c) (m m)
    (b b))
  (defstrand bank 2 (merc-conf-decommit (hash ncm item merc-conf))
    (account account) (cost cost) (n n) (ncb ncb) (bank-conf bank-conf)
    (btr btr-0) (mtr mtr-1) (c c) (m m) (b b))
  (defstrand merc 4 (for-bank for-bank)
    (bank-conf-commit (hash n (hash ncb bank-conf)))
    (bank-conf-decommit (hash ncb bank-conf)) (cost cost) (n n)
    (ncm ncm) (item item) (merc-conf merc-conf) (btr btr-0) (mtr mtr-1)
    (c c) (m m) (b b))
  (precedes ((1 0) (2 0)) ((1 0) (4 0)) ((2 1) (0 0)) ((2 1) (3 0))
    ((3 1) (4 2)) ((4 1) (3 0)) ((4 3) (1 1)))
  (non-orig (privk "enc" m) (privk "sig" c) (privk "sig" m)
    (privk "sig" b))
  (uniq-orig n ncb ncm btr mtr-0 btr-0 mtr-1)
  (facts (neq ncm ncb) (neq n ncm) (neq n ncb))
  (goals
    (forall
      ((account acct) (cost amount) (n ncb ncm data) (item merchandise)
        (bank-conf btr mtr merc-conf mtr-0 btr-0 mtr-1 text)
        (c m b name) (z z-0 z-1 strd))
      (implies
        (and (p "bank" z 2) (p "cust" z-0 3) (p "merc" z-1 2)
          (p "bank" "merc-conf-decommit" z (hash ncm item merc-conf))
          (p "bank" "account" z account) (p "bank" "cost" z cost)
          (p "bank" "n" z n) (p "bank" "ncb" z ncb)
          (p "bank" "bank-conf" z bank-conf) (p "bank" "btr" z btr)
          (p "bank" "mtr" z mtr) (p "bank" "c" z c) (p "bank" "m" z m)
          (p "bank" "b" z b) (p "cust" "account" z-0 account)
          (p "cust" "cost" z-0 cost) (p "cust" "n" z-0 n)
          (p "cust" "ncb" z-0 ncb) (p "cust" "ncm" z-0 ncm)
          (p "cust" "item" z-0 item)
          (p "cust" "merc-conf" z-0 merc-conf)
          (p "cust" "bank-conf" z-0 bank-conf)
          (p "cust" "btr" z-0 btr-0) (p "cust" "mtr" z-0 mtr-1)
          (p "cust" "c" z-0 c) (p "cust" "m" z-0 m) (p "cust" "b" z-0 b)
          (p "merc" "for-bank" z-1
            (enc n cost account bank-conf ncb
              (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
          (p "merc" "bank-conf-commit" z-1
            (hash n (hash ncb bank-conf))) (p "merc" "cost" z-1 cost)
          (p "merc" "n" z-1 n) (p "merc" "ncm" z-1 ncm)
          (p "merc" "item" z-1 item)
          (p "merc" "merc-conf" z-1 merc-conf)
          (p "merc" "mtr" z-1 mtr-0) (p "merc" "c" z-1 c)
          (p "merc" "m" z-1 m) (p "merc" "b" z-1 b) (prec z-0 0 z-1 0)
          (prec z-1 1 z 0) (non (privk "enc" m)) (non (privk "sig" c))
          (non (privk "sig" m)) (non (privk "sig" b)) (uniq-at btr z 1)
          (uniq-at mtr-0 z-1 1) (uniq-at ncm z-0 0) (uniq-at n z-0 0)
          (uniq-at ncb z-0 0) (fact neq n ncb) (fact neq n ncm)
          (fact neq ncm ncb))
        (or
          (and (= mtr-0 mtr) (= btr-0 btr) (= mtr-1 mtr)
            (p "merc" z-1 5) (p "cust" "btr" z-0 btr)
            (p "cust" "mtr" z-0 mtr)
            (p "merc" "bank-conf-decommit" z-1 (hash ncb bank-conf))
            (p "merc" "btr" z-1 btr) (p "merc" "mtr" z-1 mtr)
            (prec z 1 z-1 2) (prec z-1 3 z-0 1) (prec z-1 4 z-0 2)
            (uniq-at mtr z-1 1))
          (exists ((z-2 strd))
            (and (= btr-0 btr) (= mtr-1 mtr) (p "merc" z-2 5)
              (p "cust" "btr" z-0 btr) (p "cust" "mtr" z-0 mtr)
              (p "merc" "for-bank" z-2
                (enc n cost account bank-conf ncb
                  (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
              (p "merc" "bank-conf-commit" z-2
                (hash n (hash ncb bank-conf)))
              (p "merc" "bank-conf-decommit" z-2 (hash ncb bank-conf))
              (p "merc" "cost" z-2 cost) (p "merc" "n" z-2 n)
              (p "merc" "ncm" z-2 ncm) (p "merc" "item" z-2 item)
              (p "merc" "merc-conf" z-2 merc-conf)
              (p "merc" "btr" z-2 btr) (p "merc" "mtr" z-2 mtr)
              (p "merc" "c" z-2 c) (p "merc" "m" z-2 m)
              (p "merc" "b" z-2 b) (prec z 1 z-2 2) (prec z-0 0 z-2 0)
              (prec z-2 1 z 0) (prec z-2 3 z-0 1) (prec z-2 4 z-0 2)
              (uniq-at mtr z-2 1)))
          (exists ((z-2 strd))
            (and (= mtr-1 mtr-0) (p "bank" z-2 2) (p "merc" z-1 5)
              (p "cust" "mtr" z-0 mtr-0)
              (p "bank" "merc-conf-decommit" z-2
                (hash ncm item merc-conf))
              (p "bank" "account" z-2 account)
              (p "bank" "cost" z-2 cost) (p "bank" "n" z-2 n)
              (p "bank" "ncb" z-2 ncb)
              (p "bank" "bank-conf" z-2 bank-conf)
              (p "bank" "btr" z-2 btr-0) (p "bank" "mtr" z-2 mtr-0)
              (p "bank" "c" z-2 c) (p "bank" "m" z-2 m)
              (p "bank" "b" z-2 b)
              (p "merc" "bank-conf-decommit" z-1 (hash ncb bank-conf))
              (p "merc" "btr" z-1 btr-0) (prec z-2 1 z-1 2)
              (prec z-1 1 z-2 0) (prec z-1 3 z-0 1) (prec z-1 4 z-0 2)
              (uniq-at btr-0 z-2 1)))
          (exists ((z-2 z-3 strd))
            (and (p "bank" z-2 2) (p "merc" z-3 5)
              (p "bank" "merc-conf-decommit" z-2
                (hash ncm item merc-conf))
              (p "bank" "account" z-2 account)
              (p "bank" "cost" z-2 cost) (p "bank" "n" z-2 n)
              (p "bank" "ncb" z-2 ncb)
              (p "bank" "bank-conf" z-2 bank-conf)
              (p "bank" "btr" z-2 btr-0) (p "bank" "mtr" z-2 mtr-1)
              (p "bank" "c" z-2 c) (p "bank" "m" z-2 m)
              (p "bank" "b" z-2 b)
              (p "merc" "for-bank" z-3
                (enc n cost account bank-conf ncb
                  (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
              (p "merc" "bank-conf-commit" z-3
                (hash n (hash ncb bank-conf)))
              (p "merc" "bank-conf-decommit" z-3 (hash ncb bank-conf))
              (p "merc" "cost" z-3 cost) (p "merc" "n" z-3 n)
              (p "merc" "ncm" z-3 ncm) (p "merc" "item" z-3 item)
              (p "merc" "merc-conf" z-3 merc-conf)
              (p "merc" "btr" z-3 btr-0) (p "merc" "mtr" z-3 mtr-1)
              (p "merc" "c" z-3 c) (p "merc" "m" z-3 m)
              (p "merc" "b" z-3 b) (prec z-0 0 z-3 0) (prec z-2 1 z-3 2)
              (prec z-3 1 z-2 0) (prec z-3 3 z-0 1) (prec z-3 4 z-0 2)
              (uniq-at mtr-1 z-3 1) (uniq-at btr-0 z-2 1)))))))
  (rule cheq-merc-4)
  (operation nonce-test (added-strand merc 4) btr-0 (1 1)
    (enc (hash ncb bank-conf)
      (sign
        (bconf (hash c m b n cost (hash n (hash ncm item merc-conf)))
          btr-0 mtr-1) (privk "sig" b)) (pubk "enc" m)))
  (strand-map 0 1 2 3)
  (traces
    ((recv
       (enc
         (payreq c m b (hash cost n) (hash ncm item merc-conf) mtr
           (cat
             (sign
               (order c m b cost
                 (enc n cost account bank-conf ncb
                   (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
               (privk "sig" c))
             (enc n cost account bank-conf ncb
               (hash n (hash ncm item merc-conf)) (pubk "enc" b))))
         (pubk "enc" b)))
      (send
        (enc (hash ncb bank-conf)
          (sign
            (bconf
              (hash c m b n cost (hash n (hash ncm item merc-conf))) btr
              mtr) (privk "sig" b)) (pubk "enc" m))))
    ((send
       (enc n cost item merc-conf ncm (hash n (hash ncb bank-conf))
         (sign
           (order c m b cost
             (enc n cost account bank-conf ncb
               (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
           (privk "sig" c)) (pubk "enc" m)))
      (recv
        (sign
          (bconf (hash c m b n cost (hash n (hash ncm item merc-conf)))
            btr-0 mtr-1) (privk "sig" b)))
      (recv
        (sign
          (mconf (hash c m b n item cost (hash n (hash ncb bank-conf)))
            btr-0 mtr-1) (privk "sig" m))))
    ((recv
       (enc n cost item merc-conf ncm (hash n (hash ncb bank-conf))
         (sign
           (order c m b cost
             (enc n cost account bank-conf ncb
               (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
           (privk "sig" c)) (pubk "enc" m)))
      (send
        (enc
          (payreq c m b (hash cost n) (hash ncm item merc-conf) mtr-0
            (cat
              (sign
                (order c m b cost
                  (enc n cost account bank-conf ncb
                    (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
                (privk "sig" c))
              (enc n cost account bank-conf ncb
                (hash n (hash ncm item merc-conf)) (pubk "enc" b))))
          (pubk "enc" b))))
    ((recv
       (enc
         (payreq c m b (hash cost n) (hash ncm item merc-conf) mtr-1
           (cat
             (sign
               (order c m b cost
                 (enc n cost account bank-conf ncb
                   (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
               (privk "sig" c))
             (enc n cost account bank-conf ncb
               (hash n (hash ncm item merc-conf)) (pubk "enc" b))))
         (pubk "enc" b)))
      (send
        (enc (hash ncb bank-conf)
          (sign
            (bconf
              (hash c m b n cost (hash n (hash ncm item merc-conf)))
              btr-0 mtr-1) (privk "sig" b)) (pubk "enc" m))))
    ((recv
       (enc n cost item merc-conf ncm (hash n (hash ncb bank-conf))
         (sign (order c m b cost for-bank) (privk "sig" c))
         (pubk "enc" m)))
      (send
        (enc
          (payreq c m b (hash cost n) (hash ncm item merc-conf) mtr-1
            (cat (sign (order c m b cost for-bank) (privk "sig" c))
              for-bank)) (pubk "enc" b)))
      (recv
        (enc (hash ncb bank-conf)
          (sign
            (bconf
              (hash c m b n cost (hash n (hash ncm item merc-conf)))
              btr-0 mtr-1) (privk "sig" b)) (pubk "enc" m)))
      (send
        (sign
          (bconf (hash c m b n cost (hash n (hash ncm item merc-conf)))
            btr-0 mtr-1) (privk "sig" b)))))
  (label 35)
  (parent 31)
  (unrealized (1 2) (4 0))
  (maps
    ((0 1 2)
      ((account account) (cost cost) (n n) (ncb ncb) (ncm ncm)
        (item item) (bank-conf bank-conf) (btr btr) (mtr mtr)
        (merc-conf merc-conf) (mtr-0 mtr-0) (btr-0 btr-0) (mtr-1 mtr-1)
        (c c) (m m) (b b))))
  (comment "1 in cohort - 1 not yet seen"))

(defskeleton minipay
  (vars (account acct) (cost amount) (n ncb ncm data) (item merchandise)
    (bank-conf btr mtr merc-conf btr-0 mtr-0 mtr-1 text) (c m b name))
  (defstrand bank 2 (merc-conf-decommit (hash ncm item merc-conf))
    (account account) (cost cost) (n n) (ncb ncb) (bank-conf bank-conf)
    (btr btr) (mtr mtr) (c c) (m m) (b b))
  (defstrand cust 3 (account account) (cost cost) (n n) (ncb ncb)
    (ncm ncm) (item item) (merc-conf merc-conf) (bank-conf bank-conf)
    (btr btr-0) (mtr mtr-0) (c c) (m m) (b b))
  (defstrand bank 2 (merc-conf-decommit (hash ncm item merc-conf))
    (account account) (cost cost) (n n) (ncb ncb) (bank-conf bank-conf)
    (btr btr-0) (mtr mtr-0) (c c) (m m) (b b))
  (defstrand merc 2
    (for-bank
      (enc n cost account bank-conf ncb
        (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
    (bank-conf-commit (hash n (hash ncb bank-conf))) (cost cost) (n n)
    (ncm ncm) (item item) (merc-conf merc-conf) (mtr mtr-1) (c c) (m m)
    (b b))
  (defstrand merc 4
    (for-bank
      (enc n cost account bank-conf ncb
        (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
    (bank-conf-commit (hash n (hash ncb bank-conf)))
    (bank-conf-decommit (hash ncb bank-conf)) (cost cost) (n n)
    (ncm ncm) (item item) (merc-conf merc-conf) (btr btr-0) (mtr mtr-0)
    (c c) (m m) (b b))
  (precedes ((1 0) (3 0)) ((1 0) (4 0)) ((2 1) (4 2)) ((3 1) (2 0))
    ((4 1) (0 0)) ((4 1) (2 0)) ((4 3) (1 1)))
  (non-orig (privk "enc" m) (privk "sig" c) (privk "sig" m)
    (privk "sig" b))
  (uniq-orig n ncb ncm btr btr-0 mtr-0 mtr-1)
  (facts (neq ncm ncb) (neq n ncm) (neq n ncb))
  (goals
    (forall
      ((account acct) (cost amount) (n ncb ncm data) (item merchandise)
        (bank-conf btr mtr merc-conf mtr-0 btr-0 mtr-1 text)
        (c m b name) (z z-0 z-1 strd))
      (implies
        (and (p "bank" z 2) (p "cust" z-0 3) (p "merc" z-1 2)
          (p "bank" "merc-conf-decommit" z (hash ncm item merc-conf))
          (p "bank" "account" z account) (p "bank" "cost" z cost)
          (p "bank" "n" z n) (p "bank" "ncb" z ncb)
          (p "bank" "bank-conf" z bank-conf) (p "bank" "btr" z btr)
          (p "bank" "mtr" z mtr) (p "bank" "c" z c) (p "bank" "m" z m)
          (p "bank" "b" z b) (p "cust" "account" z-0 account)
          (p "cust" "cost" z-0 cost) (p "cust" "n" z-0 n)
          (p "cust" "ncb" z-0 ncb) (p "cust" "ncm" z-0 ncm)
          (p "cust" "item" z-0 item)
          (p "cust" "merc-conf" z-0 merc-conf)
          (p "cust" "bank-conf" z-0 bank-conf)
          (p "cust" "btr" z-0 btr-0) (p "cust" "mtr" z-0 mtr-1)
          (p "cust" "c" z-0 c) (p "cust" "m" z-0 m) (p "cust" "b" z-0 b)
          (p "merc" "for-bank" z-1
            (enc n cost account bank-conf ncb
              (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
          (p "merc" "bank-conf-commit" z-1
            (hash n (hash ncb bank-conf))) (p "merc" "cost" z-1 cost)
          (p "merc" "n" z-1 n) (p "merc" "ncm" z-1 ncm)
          (p "merc" "item" z-1 item)
          (p "merc" "merc-conf" z-1 merc-conf)
          (p "merc" "mtr" z-1 mtr-0) (p "merc" "c" z-1 c)
          (p "merc" "m" z-1 m) (p "merc" "b" z-1 b) (prec z-0 0 z-1 0)
          (prec z-1 1 z 0) (non (privk "enc" m)) (non (privk "sig" c))
          (non (privk "sig" m)) (non (privk "sig" b)) (uniq-at btr z 1)
          (uniq-at mtr-0 z-1 1) (uniq-at ncm z-0 0) (uniq-at n z-0 0)
          (uniq-at ncb z-0 0) (fact neq n ncb) (fact neq n ncm)
          (fact neq ncm ncb))
        (or
          (and (= mtr-0 mtr) (= btr-0 btr) (= mtr-1 mtr)
            (p "merc" z-1 5) (p "cust" "btr" z-0 btr)
            (p "cust" "mtr" z-0 mtr)
            (p "merc" "bank-conf-decommit" z-1 (hash ncb bank-conf))
            (p "merc" "btr" z-1 btr) (p "merc" "mtr" z-1 mtr)
            (prec z 1 z-1 2) (prec z-1 3 z-0 1) (prec z-1 4 z-0 2)
            (uniq-at mtr z-1 1))
          (exists ((z-2 strd))
            (and (= btr-0 btr) (= mtr-1 mtr) (p "merc" z-2 5)
              (p "cust" "btr" z-0 btr) (p "cust" "mtr" z-0 mtr)
              (p "merc" "for-bank" z-2
                (enc n cost account bank-conf ncb
                  (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
              (p "merc" "bank-conf-commit" z-2
                (hash n (hash ncb bank-conf)))
              (p "merc" "bank-conf-decommit" z-2 (hash ncb bank-conf))
              (p "merc" "cost" z-2 cost) (p "merc" "n" z-2 n)
              (p "merc" "ncm" z-2 ncm) (p "merc" "item" z-2 item)
              (p "merc" "merc-conf" z-2 merc-conf)
              (p "merc" "btr" z-2 btr) (p "merc" "mtr" z-2 mtr)
              (p "merc" "c" z-2 c) (p "merc" "m" z-2 m)
              (p "merc" "b" z-2 b) (prec z 1 z-2 2) (prec z-0 0 z-2 0)
              (prec z-2 1 z 0) (prec z-2 3 z-0 1) (prec z-2 4 z-0 2)
              (uniq-at mtr z-2 1)))
          (exists ((z-2 strd))
            (and (= mtr-1 mtr-0) (p "bank" z-2 2) (p "merc" z-1 5)
              (p "cust" "mtr" z-0 mtr-0)
              (p "bank" "merc-conf-decommit" z-2
                (hash ncm item merc-conf))
              (p "bank" "account" z-2 account)
              (p "bank" "cost" z-2 cost) (p "bank" "n" z-2 n)
              (p "bank" "ncb" z-2 ncb)
              (p "bank" "bank-conf" z-2 bank-conf)
              (p "bank" "btr" z-2 btr-0) (p "bank" "mtr" z-2 mtr-0)
              (p "bank" "c" z-2 c) (p "bank" "m" z-2 m)
              (p "bank" "b" z-2 b)
              (p "merc" "bank-conf-decommit" z-1 (hash ncb bank-conf))
              (p "merc" "btr" z-1 btr-0) (prec z-2 1 z-1 2)
              (prec z-1 1 z-2 0) (prec z-1 3 z-0 1) (prec z-1 4 z-0 2)
              (uniq-at btr-0 z-2 1)))
          (exists ((z-2 z-3 strd))
            (and (p "bank" z-2 2) (p "merc" z-3 5)
              (p "bank" "merc-conf-decommit" z-2
                (hash ncm item merc-conf))
              (p "bank" "account" z-2 account)
              (p "bank" "cost" z-2 cost) (p "bank" "n" z-2 n)
              (p "bank" "ncb" z-2 ncb)
              (p "bank" "bank-conf" z-2 bank-conf)
              (p "bank" "btr" z-2 btr-0) (p "bank" "mtr" z-2 mtr-1)
              (p "bank" "c" z-2 c) (p "bank" "m" z-2 m)
              (p "bank" "b" z-2 b)
              (p "merc" "for-bank" z-3
                (enc n cost account bank-conf ncb
                  (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
              (p "merc" "bank-conf-commit" z-3
                (hash n (hash ncb bank-conf)))
              (p "merc" "bank-conf-decommit" z-3 (hash ncb bank-conf))
              (p "merc" "cost" z-3 cost) (p "merc" "n" z-3 n)
              (p "merc" "ncm" z-3 ncm) (p "merc" "item" z-3 item)
              (p "merc" "merc-conf" z-3 merc-conf)
              (p "merc" "btr" z-3 btr-0) (p "merc" "mtr" z-3 mtr-1)
              (p "merc" "c" z-3 c) (p "merc" "m" z-3 m)
              (p "merc" "b" z-3 b) (prec z-0 0 z-3 0) (prec z-2 1 z-3 2)
              (prec z-3 1 z-2 0) (prec z-3 3 z-0 1) (prec z-3 4 z-0 2)
              (uniq-at mtr-1 z-3 1) (uniq-at btr-0 z-2 1)))))))
  (operation nonce-test (displaced 2 5 merc 4) btr-0 (1 1)
    (enc (hash ncb bank-conf)
      (sign
        (bconf (hash c m b n cost (hash n (hash ncm item merc-conf)))
          btr-0 mtr-0) (privk "sig" b)) (pubk "enc" m)))
  (strand-map 0 1 4 2 3)
  (traces
    ((recv
       (enc
         (payreq c m b (hash cost n) (hash ncm item merc-conf) mtr
           (cat
             (sign
               (order c m b cost
                 (enc n cost account bank-conf ncb
                   (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
               (privk "sig" c))
             (enc n cost account bank-conf ncb
               (hash n (hash ncm item merc-conf)) (pubk "enc" b))))
         (pubk "enc" b)))
      (send
        (enc (hash ncb bank-conf)
          (sign
            (bconf
              (hash c m b n cost (hash n (hash ncm item merc-conf))) btr
              mtr) (privk "sig" b)) (pubk "enc" m))))
    ((send
       (enc n cost item merc-conf ncm (hash n (hash ncb bank-conf))
         (sign
           (order c m b cost
             (enc n cost account bank-conf ncb
               (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
           (privk "sig" c)) (pubk "enc" m)))
      (recv
        (sign
          (bconf (hash c m b n cost (hash n (hash ncm item merc-conf)))
            btr-0 mtr-0) (privk "sig" b)))
      (recv
        (sign
          (mconf (hash c m b n item cost (hash n (hash ncb bank-conf)))
            btr-0 mtr-0) (privk "sig" m))))
    ((recv
       (enc
         (payreq c m b (hash cost n) (hash ncm item merc-conf) mtr-0
           (cat
             (sign
               (order c m b cost
                 (enc n cost account bank-conf ncb
                   (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
               (privk "sig" c))
             (enc n cost account bank-conf ncb
               (hash n (hash ncm item merc-conf)) (pubk "enc" b))))
         (pubk "enc" b)))
      (send
        (enc (hash ncb bank-conf)
          (sign
            (bconf
              (hash c m b n cost (hash n (hash ncm item merc-conf)))
              btr-0 mtr-0) (privk "sig" b)) (pubk "enc" m))))
    ((recv
       (enc n cost item merc-conf ncm (hash n (hash ncb bank-conf))
         (sign
           (order c m b cost
             (enc n cost account bank-conf ncb
               (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
           (privk "sig" c)) (pubk "enc" m)))
      (send
        (enc
          (payreq c m b (hash cost n) (hash ncm item merc-conf) mtr-1
            (cat
              (sign
                (order c m b cost
                  (enc n cost account bank-conf ncb
                    (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
                (privk "sig" c))
              (enc n cost account bank-conf ncb
                (hash n (hash ncm item merc-conf)) (pubk "enc" b))))
          (pubk "enc" b))))
    ((recv
       (enc n cost item merc-conf ncm (hash n (hash ncb bank-conf))
         (sign
           (order c m b cost
             (enc n cost account bank-conf ncb
               (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
           (privk "sig" c)) (pubk "enc" m)))
      (send
        (enc
          (payreq c m b (hash cost n) (hash ncm item merc-conf) mtr-0
            (cat
              (sign
                (order c m b cost
                  (enc n cost account bank-conf ncb
                    (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
                (privk "sig" c))
              (enc n cost account bank-conf ncb
                (hash n (hash ncm item merc-conf)) (pubk "enc" b))))
          (pubk "enc" b)))
      (recv
        (enc (hash ncb bank-conf)
          (sign
            (bconf
              (hash c m b n cost (hash n (hash ncm item merc-conf)))
              btr-0 mtr-0) (privk "sig" b)) (pubk "enc" m)))
      (send
        (sign
          (bconf (hash c m b n cost (hash n (hash ncm item merc-conf)))
            btr-0 mtr-0) (privk "sig" b)))))
  (label 36)
  (parent 32)
  (unrealized (1 2))
  (maps
    ((0 1 4)
      ((account account) (cost cost) (n n) (ncb ncb) (ncm ncm)
        (item item) (bank-conf bank-conf) (btr btr) (mtr mtr)
        (merc-conf merc-conf) (mtr-0 mtr-0) (btr-0 btr-0) (mtr-1 mtr-0)
        (c c) (m m) (b b))))
  (comment "1 in cohort - 1 not yet seen"))

(defskeleton minipay
  (vars (account acct) (cost amount) (n ncb ncm data) (item merchandise)
    (bank-conf btr mtr merc-conf mtr-0 btr-0 mtr-1 text) (c m b name))
  (defstrand bank 2 (merc-conf-decommit (hash ncm item merc-conf))
    (account account) (cost cost) (n n) (ncb ncb) (bank-conf bank-conf)
    (btr btr) (mtr mtr) (c c) (m m) (b b))
  (defstrand cust 3 (account account) (cost cost) (n n) (ncb ncb)
    (ncm ncm) (item item) (merc-conf merc-conf) (bank-conf bank-conf)
    (btr btr-0) (mtr mtr-1) (c c) (m m) (b b))
  (defstrand merc 2
    (for-bank
      (enc n cost account bank-conf ncb
        (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
    (bank-conf-commit (hash n (hash ncb bank-conf))) (cost cost) (n n)
    (ncm ncm) (item item) (merc-conf merc-conf) (mtr mtr-0) (c c) (m m)
    (b b))
  (defstrand bank 2 (merc-conf-decommit (hash ncm item merc-conf))
    (account account) (cost cost) (n n) (ncb ncb) (bank-conf bank-conf)
    (btr btr-0) (mtr mtr-1) (c c) (m m) (b b))
  (defstrand merc 4
    (for-bank
      (enc n cost account bank-conf ncb
        (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
    (bank-conf-commit (hash n (hash ncb bank-conf)))
    (bank-conf-decommit (hash ncb bank-conf)) (cost cost) (n n)
    (ncm ncm) (item item) (merc-conf merc-conf) (btr btr-0) (mtr mtr-1)
    (c c) (m m) (b b))
  (precedes ((1 0) (2 0)) ((1 0) (4 0)) ((2 1) (0 0)) ((3 1) (4 2))
    ((4 1) (3 0)) ((4 3) (1 1)))
  (non-orig (privk "enc" m) (privk "sig" c) (privk "sig" m)
    (privk "sig" b))
  (uniq-orig n ncb ncm btr mtr-0 btr-0 mtr-1)
  (facts (neq ncm ncb) (neq n ncm) (neq n ncb))
  (goals
    (forall
      ((account acct) (cost amount) (n ncb ncm data) (item merchandise)
        (bank-conf btr mtr merc-conf mtr-0 btr-0 mtr-1 text)
        (c m b name) (z z-0 z-1 strd))
      (implies
        (and (p "bank" z 2) (p "cust" z-0 3) (p "merc" z-1 2)
          (p "bank" "merc-conf-decommit" z (hash ncm item merc-conf))
          (p "bank" "account" z account) (p "bank" "cost" z cost)
          (p "bank" "n" z n) (p "bank" "ncb" z ncb)
          (p "bank" "bank-conf" z bank-conf) (p "bank" "btr" z btr)
          (p "bank" "mtr" z mtr) (p "bank" "c" z c) (p "bank" "m" z m)
          (p "bank" "b" z b) (p "cust" "account" z-0 account)
          (p "cust" "cost" z-0 cost) (p "cust" "n" z-0 n)
          (p "cust" "ncb" z-0 ncb) (p "cust" "ncm" z-0 ncm)
          (p "cust" "item" z-0 item)
          (p "cust" "merc-conf" z-0 merc-conf)
          (p "cust" "bank-conf" z-0 bank-conf)
          (p "cust" "btr" z-0 btr-0) (p "cust" "mtr" z-0 mtr-1)
          (p "cust" "c" z-0 c) (p "cust" "m" z-0 m) (p "cust" "b" z-0 b)
          (p "merc" "for-bank" z-1
            (enc n cost account bank-conf ncb
              (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
          (p "merc" "bank-conf-commit" z-1
            (hash n (hash ncb bank-conf))) (p "merc" "cost" z-1 cost)
          (p "merc" "n" z-1 n) (p "merc" "ncm" z-1 ncm)
          (p "merc" "item" z-1 item)
          (p "merc" "merc-conf" z-1 merc-conf)
          (p "merc" "mtr" z-1 mtr-0) (p "merc" "c" z-1 c)
          (p "merc" "m" z-1 m) (p "merc" "b" z-1 b) (prec z-0 0 z-1 0)
          (prec z-1 1 z 0) (non (privk "enc" m)) (non (privk "sig" c))
          (non (privk "sig" m)) (non (privk "sig" b)) (uniq-at btr z 1)
          (uniq-at mtr-0 z-1 1) (uniq-at ncm z-0 0) (uniq-at n z-0 0)
          (uniq-at ncb z-0 0) (fact neq n ncb) (fact neq n ncm)
          (fact neq ncm ncb))
        (or
          (and (= mtr-0 mtr) (= btr-0 btr) (= mtr-1 mtr)
            (p "merc" z-1 5) (p "cust" "btr" z-0 btr)
            (p "cust" "mtr" z-0 mtr)
            (p "merc" "bank-conf-decommit" z-1 (hash ncb bank-conf))
            (p "merc" "btr" z-1 btr) (p "merc" "mtr" z-1 mtr)
            (prec z 1 z-1 2) (prec z-1 3 z-0 1) (prec z-1 4 z-0 2)
            (uniq-at mtr z-1 1))
          (exists ((z-2 strd))
            (and (= btr-0 btr) (= mtr-1 mtr) (p "merc" z-2 5)
              (p "cust" "btr" z-0 btr) (p "cust" "mtr" z-0 mtr)
              (p "merc" "for-bank" z-2
                (enc n cost account bank-conf ncb
                  (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
              (p "merc" "bank-conf-commit" z-2
                (hash n (hash ncb bank-conf)))
              (p "merc" "bank-conf-decommit" z-2 (hash ncb bank-conf))
              (p "merc" "cost" z-2 cost) (p "merc" "n" z-2 n)
              (p "merc" "ncm" z-2 ncm) (p "merc" "item" z-2 item)
              (p "merc" "merc-conf" z-2 merc-conf)
              (p "merc" "btr" z-2 btr) (p "merc" "mtr" z-2 mtr)
              (p "merc" "c" z-2 c) (p "merc" "m" z-2 m)
              (p "merc" "b" z-2 b) (prec z 1 z-2 2) (prec z-0 0 z-2 0)
              (prec z-2 1 z 0) (prec z-2 3 z-0 1) (prec z-2 4 z-0 2)
              (uniq-at mtr z-2 1)))
          (exists ((z-2 strd))
            (and (= mtr-1 mtr-0) (p "bank" z-2 2) (p "merc" z-1 5)
              (p "cust" "mtr" z-0 mtr-0)
              (p "bank" "merc-conf-decommit" z-2
                (hash ncm item merc-conf))
              (p "bank" "account" z-2 account)
              (p "bank" "cost" z-2 cost) (p "bank" "n" z-2 n)
              (p "bank" "ncb" z-2 ncb)
              (p "bank" "bank-conf" z-2 bank-conf)
              (p "bank" "btr" z-2 btr-0) (p "bank" "mtr" z-2 mtr-0)
              (p "bank" "c" z-2 c) (p "bank" "m" z-2 m)
              (p "bank" "b" z-2 b)
              (p "merc" "bank-conf-decommit" z-1 (hash ncb bank-conf))
              (p "merc" "btr" z-1 btr-0) (prec z-2 1 z-1 2)
              (prec z-1 1 z-2 0) (prec z-1 3 z-0 1) (prec z-1 4 z-0 2)
              (uniq-at btr-0 z-2 1)))
          (exists ((z-2 z-3 strd))
            (and (p "bank" z-2 2) (p "merc" z-3 5)
              (p "bank" "merc-conf-decommit" z-2
                (hash ncm item merc-conf))
              (p "bank" "account" z-2 account)
              (p "bank" "cost" z-2 cost) (p "bank" "n" z-2 n)
              (p "bank" "ncb" z-2 ncb)
              (p "bank" "bank-conf" z-2 bank-conf)
              (p "bank" "btr" z-2 btr-0) (p "bank" "mtr" z-2 mtr-1)
              (p "bank" "c" z-2 c) (p "bank" "m" z-2 m)
              (p "bank" "b" z-2 b)
              (p "merc" "for-bank" z-3
                (enc n cost account bank-conf ncb
                  (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
              (p "merc" "bank-conf-commit" z-3
                (hash n (hash ncb bank-conf)))
              (p "merc" "bank-conf-decommit" z-3 (hash ncb bank-conf))
              (p "merc" "cost" z-3 cost) (p "merc" "n" z-3 n)
              (p "merc" "ncm" z-3 ncm) (p "merc" "item" z-3 item)
              (p "merc" "merc-conf" z-3 merc-conf)
              (p "merc" "btr" z-3 btr-0) (p "merc" "mtr" z-3 mtr-1)
              (p "merc" "c" z-3 c) (p "merc" "m" z-3 m)
              (p "merc" "b" z-3 b) (prec z-0 0 z-3 0) (prec z-2 1 z-3 2)
              (prec z-3 1 z-2 0) (prec z-3 3 z-0 1) (prec z-3 4 z-0 2)
              (uniq-at mtr-1 z-3 1) (uniq-at btr-0 z-2 1)))))))
  (operation nonce-test (displaced 4 5 merc 4) btr-0 (1 1)
    (enc (hash ncb bank-conf)
      (sign
        (bconf (hash c m b n cost (hash n (hash ncm item merc-conf)))
          btr-0 mtr-1) (privk "sig" b)) (pubk "enc" m)))
  (strand-map 0 1 2 3 4)
  (traces
    ((recv
       (enc
         (payreq c m b (hash cost n) (hash ncm item merc-conf) mtr
           (cat
             (sign
               (order c m b cost
                 (enc n cost account bank-conf ncb
                   (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
               (privk "sig" c))
             (enc n cost account bank-conf ncb
               (hash n (hash ncm item merc-conf)) (pubk "enc" b))))
         (pubk "enc" b)))
      (send
        (enc (hash ncb bank-conf)
          (sign
            (bconf
              (hash c m b n cost (hash n (hash ncm item merc-conf))) btr
              mtr) (privk "sig" b)) (pubk "enc" m))))
    ((send
       (enc n cost item merc-conf ncm (hash n (hash ncb bank-conf))
         (sign
           (order c m b cost
             (enc n cost account bank-conf ncb
               (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
           (privk "sig" c)) (pubk "enc" m)))
      (recv
        (sign
          (bconf (hash c m b n cost (hash n (hash ncm item merc-conf)))
            btr-0 mtr-1) (privk "sig" b)))
      (recv
        (sign
          (mconf (hash c m b n item cost (hash n (hash ncb bank-conf)))
            btr-0 mtr-1) (privk "sig" m))))
    ((recv
       (enc n cost item merc-conf ncm (hash n (hash ncb bank-conf))
         (sign
           (order c m b cost
             (enc n cost account bank-conf ncb
               (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
           (privk "sig" c)) (pubk "enc" m)))
      (send
        (enc
          (payreq c m b (hash cost n) (hash ncm item merc-conf) mtr-0
            (cat
              (sign
                (order c m b cost
                  (enc n cost account bank-conf ncb
                    (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
                (privk "sig" c))
              (enc n cost account bank-conf ncb
                (hash n (hash ncm item merc-conf)) (pubk "enc" b))))
          (pubk "enc" b))))
    ((recv
       (enc
         (payreq c m b (hash cost n) (hash ncm item merc-conf) mtr-1
           (cat
             (sign
               (order c m b cost
                 (enc n cost account bank-conf ncb
                   (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
               (privk "sig" c))
             (enc n cost account bank-conf ncb
               (hash n (hash ncm item merc-conf)) (pubk "enc" b))))
         (pubk "enc" b)))
      (send
        (enc (hash ncb bank-conf)
          (sign
            (bconf
              (hash c m b n cost (hash n (hash ncm item merc-conf)))
              btr-0 mtr-1) (privk "sig" b)) (pubk "enc" m))))
    ((recv
       (enc n cost item merc-conf ncm (hash n (hash ncb bank-conf))
         (sign
           (order c m b cost
             (enc n cost account bank-conf ncb
               (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
           (privk "sig" c)) (pubk "enc" m)))
      (send
        (enc
          (payreq c m b (hash cost n) (hash ncm item merc-conf) mtr-1
            (cat
              (sign
                (order c m b cost
                  (enc n cost account bank-conf ncb
                    (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
                (privk "sig" c))
              (enc n cost account bank-conf ncb
                (hash n (hash ncm item merc-conf)) (pubk "enc" b))))
          (pubk "enc" b)))
      (recv
        (enc (hash ncb bank-conf)
          (sign
            (bconf
              (hash c m b n cost (hash n (hash ncm item merc-conf)))
              btr-0 mtr-1) (privk "sig" b)) (pubk "enc" m)))
      (send
        (sign
          (bconf (hash c m b n cost (hash n (hash ncm item merc-conf)))
            btr-0 mtr-1) (privk "sig" b)))))
  (label 37)
  (parent 32)
  (unrealized (1 2))
  (maps
    ((0 1 2)
      ((account account) (cost cost) (n n) (ncb ncb) (ncm ncm)
        (item item) (bank-conf bank-conf) (btr btr) (mtr mtr)
        (merc-conf merc-conf) (mtr-0 mtr-0) (btr-0 btr-0) (mtr-1 mtr-1)
        (c c) (m m) (b b))))
  (comment "1 in cohort - 1 not yet seen"))

(defskeleton minipay
  (vars (for-bank mesg) (account acct) (cost amount) (n ncb ncm data)
    (item merchandise)
    (bank-conf btr mtr merc-conf mtr-0 btr-0 mtr-1 mtr-2 text)
    (c m b name))
  (defstrand bank 2 (merc-conf-decommit (hash ncm item merc-conf))
    (account account) (cost cost) (n n) (ncb ncb) (bank-conf bank-conf)
    (btr btr) (mtr mtr) (c c) (m m) (b b))
  (defstrand cust 3 (account account) (cost cost) (n n) (ncb ncb)
    (ncm ncm) (item item) (merc-conf merc-conf) (bank-conf bank-conf)
    (btr btr-0) (mtr mtr-1) (c c) (m m) (b b))
  (defstrand merc 2
    (for-bank
      (enc n cost account bank-conf ncb
        (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
    (bank-conf-commit (hash n (hash ncb bank-conf))) (cost cost) (n n)
    (ncm ncm) (item item) (merc-conf merc-conf) (mtr mtr-0) (c c) (m m)
    (b b))
  (defstrand bank 2 (merc-conf-decommit (hash ncm item merc-conf))
    (account account) (cost cost) (n n) (ncb ncb) (bank-conf bank-conf)
    (btr btr-0) (mtr mtr-1) (c c) (m m) (b b))
  (defstrand merc 2
    (for-bank
      (enc n cost account bank-conf ncb
        (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
    (bank-conf-commit (hash n (hash ncb bank-conf))) (cost cost) (n n)
    (ncm ncm) (item item) (merc-conf merc-conf) (mtr mtr-2) (c c) (m m)
    (b b))
  (defstrand merc 4 (for-bank for-bank)
    (bank-conf-commit (hash n (hash ncb bank-conf)))
    (bank-conf-decommit (hash ncb bank-conf)) (cost cost) (n n)
    (ncm ncm) (item item) (merc-conf merc-conf) (btr btr-0) (mtr mtr-1)
    (c c) (m m) (b b))
  (precedes ((1 0) (2 0)) ((1 0) (4 0)) ((1 0) (5 0)) ((2 1) (0 0))
    ((3 1) (5 2)) ((4 1) (3 0)) ((5 1) (3 0)) ((5 3) (1 1)))
  (non-orig (privk "enc" m) (privk "sig" c) (privk "sig" m)
    (privk "sig" b))
  (uniq-orig n ncb ncm btr mtr-0 btr-0 mtr-1 mtr-2)
  (facts (neq ncm ncb) (neq n ncm) (neq n ncb))
  (goals
    (forall
      ((account acct) (cost amount) (n ncb ncm data) (item merchandise)
        (bank-conf btr mtr merc-conf mtr-0 btr-0 mtr-1 text)
        (c m b name) (z z-0 z-1 strd))
      (implies
        (and (p "bank" z 2) (p "cust" z-0 3) (p "merc" z-1 2)
          (p "bank" "merc-conf-decommit" z (hash ncm item merc-conf))
          (p "bank" "account" z account) (p "bank" "cost" z cost)
          (p "bank" "n" z n) (p "bank" "ncb" z ncb)
          (p "bank" "bank-conf" z bank-conf) (p "bank" "btr" z btr)
          (p "bank" "mtr" z mtr) (p "bank" "c" z c) (p "bank" "m" z m)
          (p "bank" "b" z b) (p "cust" "account" z-0 account)
          (p "cust" "cost" z-0 cost) (p "cust" "n" z-0 n)
          (p "cust" "ncb" z-0 ncb) (p "cust" "ncm" z-0 ncm)
          (p "cust" "item" z-0 item)
          (p "cust" "merc-conf" z-0 merc-conf)
          (p "cust" "bank-conf" z-0 bank-conf)
          (p "cust" "btr" z-0 btr-0) (p "cust" "mtr" z-0 mtr-1)
          (p "cust" "c" z-0 c) (p "cust" "m" z-0 m) (p "cust" "b" z-0 b)
          (p "merc" "for-bank" z-1
            (enc n cost account bank-conf ncb
              (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
          (p "merc" "bank-conf-commit" z-1
            (hash n (hash ncb bank-conf))) (p "merc" "cost" z-1 cost)
          (p "merc" "n" z-1 n) (p "merc" "ncm" z-1 ncm)
          (p "merc" "item" z-1 item)
          (p "merc" "merc-conf" z-1 merc-conf)
          (p "merc" "mtr" z-1 mtr-0) (p "merc" "c" z-1 c)
          (p "merc" "m" z-1 m) (p "merc" "b" z-1 b) (prec z-0 0 z-1 0)
          (prec z-1 1 z 0) (non (privk "enc" m)) (non (privk "sig" c))
          (non (privk "sig" m)) (non (privk "sig" b)) (uniq-at btr z 1)
          (uniq-at mtr-0 z-1 1) (uniq-at ncm z-0 0) (uniq-at n z-0 0)
          (uniq-at ncb z-0 0) (fact neq n ncb) (fact neq n ncm)
          (fact neq ncm ncb))
        (or
          (and (= mtr-0 mtr) (= btr-0 btr) (= mtr-1 mtr)
            (p "merc" z-1 5) (p "cust" "btr" z-0 btr)
            (p "cust" "mtr" z-0 mtr)
            (p "merc" "bank-conf-decommit" z-1 (hash ncb bank-conf))
            (p "merc" "btr" z-1 btr) (p "merc" "mtr" z-1 mtr)
            (prec z 1 z-1 2) (prec z-1 3 z-0 1) (prec z-1 4 z-0 2)
            (uniq-at mtr z-1 1))
          (exists ((z-2 strd))
            (and (= btr-0 btr) (= mtr-1 mtr) (p "merc" z-2 5)
              (p "cust" "btr" z-0 btr) (p "cust" "mtr" z-0 mtr)
              (p "merc" "for-bank" z-2
                (enc n cost account bank-conf ncb
                  (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
              (p "merc" "bank-conf-commit" z-2
                (hash n (hash ncb bank-conf)))
              (p "merc" "bank-conf-decommit" z-2 (hash ncb bank-conf))
              (p "merc" "cost" z-2 cost) (p "merc" "n" z-2 n)
              (p "merc" "ncm" z-2 ncm) (p "merc" "item" z-2 item)
              (p "merc" "merc-conf" z-2 merc-conf)
              (p "merc" "btr" z-2 btr) (p "merc" "mtr" z-2 mtr)
              (p "merc" "c" z-2 c) (p "merc" "m" z-2 m)
              (p "merc" "b" z-2 b) (prec z 1 z-2 2) (prec z-0 0 z-2 0)
              (prec z-2 1 z 0) (prec z-2 3 z-0 1) (prec z-2 4 z-0 2)
              (uniq-at mtr z-2 1)))
          (exists ((z-2 strd))
            (and (= mtr-1 mtr-0) (p "bank" z-2 2) (p "merc" z-1 5)
              (p "cust" "mtr" z-0 mtr-0)
              (p "bank" "merc-conf-decommit" z-2
                (hash ncm item merc-conf))
              (p "bank" "account" z-2 account)
              (p "bank" "cost" z-2 cost) (p "bank" "n" z-2 n)
              (p "bank" "ncb" z-2 ncb)
              (p "bank" "bank-conf" z-2 bank-conf)
              (p "bank" "btr" z-2 btr-0) (p "bank" "mtr" z-2 mtr-0)
              (p "bank" "c" z-2 c) (p "bank" "m" z-2 m)
              (p "bank" "b" z-2 b)
              (p "merc" "bank-conf-decommit" z-1 (hash ncb bank-conf))
              (p "merc" "btr" z-1 btr-0) (prec z-2 1 z-1 2)
              (prec z-1 1 z-2 0) (prec z-1 3 z-0 1) (prec z-1 4 z-0 2)
              (uniq-at btr-0 z-2 1)))
          (exists ((z-2 z-3 strd))
            (and (p "bank" z-2 2) (p "merc" z-3 5)
              (p "bank" "merc-conf-decommit" z-2
                (hash ncm item merc-conf))
              (p "bank" "account" z-2 account)
              (p "bank" "cost" z-2 cost) (p "bank" "n" z-2 n)
              (p "bank" "ncb" z-2 ncb)
              (p "bank" "bank-conf" z-2 bank-conf)
              (p "bank" "btr" z-2 btr-0) (p "bank" "mtr" z-2 mtr-1)
              (p "bank" "c" z-2 c) (p "bank" "m" z-2 m)
              (p "bank" "b" z-2 b)
              (p "merc" "for-bank" z-3
                (enc n cost account bank-conf ncb
                  (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
              (p "merc" "bank-conf-commit" z-3
                (hash n (hash ncb bank-conf)))
              (p "merc" "bank-conf-decommit" z-3 (hash ncb bank-conf))
              (p "merc" "cost" z-3 cost) (p "merc" "n" z-3 n)
              (p "merc" "ncm" z-3 ncm) (p "merc" "item" z-3 item)
              (p "merc" "merc-conf" z-3 merc-conf)
              (p "merc" "btr" z-3 btr-0) (p "merc" "mtr" z-3 mtr-1)
              (p "merc" "c" z-3 c) (p "merc" "m" z-3 m)
              (p "merc" "b" z-3 b) (prec z-0 0 z-3 0) (prec z-2 1 z-3 2)
              (prec z-3 1 z-2 0) (prec z-3 3 z-0 1) (prec z-3 4 z-0 2)
              (uniq-at mtr-1 z-3 1) (uniq-at btr-0 z-2 1)))))))
  (rule cheq-merc-4)
  (operation nonce-test (added-strand merc 4) btr-0 (1 1)
    (enc (hash ncb bank-conf)
      (sign
        (bconf (hash c m b n cost (hash n (hash ncm item merc-conf)))
          btr-0 mtr-1) (privk "sig" b)) (pubk "enc" m)))
  (strand-map 0 1 2 3 4)
  (traces
    ((recv
       (enc
         (payreq c m b (hash cost n) (hash ncm item merc-conf) mtr
           (cat
             (sign
               (order c m b cost
                 (enc n cost account bank-conf ncb
                   (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
               (privk "sig" c))
             (enc n cost account bank-conf ncb
               (hash n (hash ncm item merc-conf)) (pubk "enc" b))))
         (pubk "enc" b)))
      (send
        (enc (hash ncb bank-conf)
          (sign
            (bconf
              (hash c m b n cost (hash n (hash ncm item merc-conf))) btr
              mtr) (privk "sig" b)) (pubk "enc" m))))
    ((send
       (enc n cost item merc-conf ncm (hash n (hash ncb bank-conf))
         (sign
           (order c m b cost
             (enc n cost account bank-conf ncb
               (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
           (privk "sig" c)) (pubk "enc" m)))
      (recv
        (sign
          (bconf (hash c m b n cost (hash n (hash ncm item merc-conf)))
            btr-0 mtr-1) (privk "sig" b)))
      (recv
        (sign
          (mconf (hash c m b n item cost (hash n (hash ncb bank-conf)))
            btr-0 mtr-1) (privk "sig" m))))
    ((recv
       (enc n cost item merc-conf ncm (hash n (hash ncb bank-conf))
         (sign
           (order c m b cost
             (enc n cost account bank-conf ncb
               (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
           (privk "sig" c)) (pubk "enc" m)))
      (send
        (enc
          (payreq c m b (hash cost n) (hash ncm item merc-conf) mtr-0
            (cat
              (sign
                (order c m b cost
                  (enc n cost account bank-conf ncb
                    (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
                (privk "sig" c))
              (enc n cost account bank-conf ncb
                (hash n (hash ncm item merc-conf)) (pubk "enc" b))))
          (pubk "enc" b))))
    ((recv
       (enc
         (payreq c m b (hash cost n) (hash ncm item merc-conf) mtr-1
           (cat
             (sign
               (order c m b cost
                 (enc n cost account bank-conf ncb
                   (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
               (privk "sig" c))
             (enc n cost account bank-conf ncb
               (hash n (hash ncm item merc-conf)) (pubk "enc" b))))
         (pubk "enc" b)))
      (send
        (enc (hash ncb bank-conf)
          (sign
            (bconf
              (hash c m b n cost (hash n (hash ncm item merc-conf)))
              btr-0 mtr-1) (privk "sig" b)) (pubk "enc" m))))
    ((recv
       (enc n cost item merc-conf ncm (hash n (hash ncb bank-conf))
         (sign
           (order c m b cost
             (enc n cost account bank-conf ncb
               (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
           (privk "sig" c)) (pubk "enc" m)))
      (send
        (enc
          (payreq c m b (hash cost n) (hash ncm item merc-conf) mtr-2
            (cat
              (sign
                (order c m b cost
                  (enc n cost account bank-conf ncb
                    (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
                (privk "sig" c))
              (enc n cost account bank-conf ncb
                (hash n (hash ncm item merc-conf)) (pubk "enc" b))))
          (pubk "enc" b))))
    ((recv
       (enc n cost item merc-conf ncm (hash n (hash ncb bank-conf))
         (sign (order c m b cost for-bank) (privk "sig" c))
         (pubk "enc" m)))
      (send
        (enc
          (payreq c m b (hash cost n) (hash ncm item merc-conf) mtr-1
            (cat (sign (order c m b cost for-bank) (privk "sig" c))
              for-bank)) (pubk "enc" b)))
      (recv
        (enc (hash ncb bank-conf)
          (sign
            (bconf
              (hash c m b n cost (hash n (hash ncm item merc-conf)))
              btr-0 mtr-1) (privk "sig" b)) (pubk "enc" m)))
      (send
        (sign
          (bconf (hash c m b n cost (hash n (hash ncm item merc-conf)))
            btr-0 mtr-1) (privk "sig" b)))))
  (label 38)
  (parent 32)
  (unrealized (1 2) (5 0))
  (maps
    ((0 1 2)
      ((account account) (cost cost) (n n) (ncb ncb) (ncm ncm)
        (item item) (bank-conf bank-conf) (btr btr) (mtr mtr)
        (merc-conf merc-conf) (mtr-0 mtr-0) (btr-0 btr-0) (mtr-1 mtr-1)
        (c c) (m m) (b b))))
  (comment "1 in cohort - 1 not yet seen"))

(defskeleton minipay
  (vars (account acct) (cost amount) (n ncb ncm data) (item merchandise)
    (bank-conf btr mtr btr-0 mtr-0 merc-conf text) (c m b name))
  (defstrand bank 2 (merc-conf-decommit (hash ncm item merc-conf))
    (account account) (cost cost) (n n) (ncb ncb) (bank-conf bank-conf)
    (btr btr) (mtr mtr) (c c) (m m) (b b))
  (defstrand cust 3 (account account) (cost cost) (n n) (ncb ncb)
    (ncm ncm) (item item) (merc-conf merc-conf) (bank-conf bank-conf)
    (btr btr-0) (mtr mtr-0) (c c) (m m) (b b))
  (defstrand bank 2 (merc-conf-decommit (hash ncm item merc-conf))
    (account account) (cost cost) (n n) (ncb ncb) (bank-conf bank-conf)
    (btr btr-0) (mtr mtr-0) (c c) (m m) (b b))
  (defstrand merc 5
    (for-bank
      (enc n cost account bank-conf ncb
        (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
    (bank-conf-commit (hash n (hash ncb bank-conf)))
    (bank-conf-decommit (hash ncb bank-conf)) (cost cost) (n n)
    (ncm ncm) (item item) (merc-conf merc-conf) (btr btr-0) (mtr mtr-0)
    (c c) (m m) (b b))
  (precedes ((1 0) (3 0)) ((2 1) (3 2)) ((3 1) (0 0)) ((3 1) (2 0))
    ((3 3) (1 1)) ((3 4) (1 2)))
  (non-orig (privk "enc" m) (privk "sig" c) (privk "sig" m)
    (privk "sig" b))
  (uniq-orig n ncb ncm btr btr-0 mtr-0)
  (facts (neq ncm ncb) (neq n ncm) (neq n ncb))
  (goals
    (forall
      ((account acct) (cost amount) (n ncb ncm data) (item merchandise)
        (bank-conf btr mtr merc-conf mtr-0 btr-0 mtr-1 text)
        (c m b name) (z z-0 z-1 strd))
      (implies
        (and (p "bank" z 2) (p "cust" z-0 3) (p "merc" z-1 2)
          (p "bank" "merc-conf-decommit" z (hash ncm item merc-conf))
          (p "bank" "account" z account) (p "bank" "cost" z cost)
          (p "bank" "n" z n) (p "bank" "ncb" z ncb)
          (p "bank" "bank-conf" z bank-conf) (p "bank" "btr" z btr)
          (p "bank" "mtr" z mtr) (p "bank" "c" z c) (p "bank" "m" z m)
          (p "bank" "b" z b) (p "cust" "account" z-0 account)
          (p "cust" "cost" z-0 cost) (p "cust" "n" z-0 n)
          (p "cust" "ncb" z-0 ncb) (p "cust" "ncm" z-0 ncm)
          (p "cust" "item" z-0 item)
          (p "cust" "merc-conf" z-0 merc-conf)
          (p "cust" "bank-conf" z-0 bank-conf)
          (p "cust" "btr" z-0 btr-0) (p "cust" "mtr" z-0 mtr-1)
          (p "cust" "c" z-0 c) (p "cust" "m" z-0 m) (p "cust" "b" z-0 b)
          (p "merc" "for-bank" z-1
            (enc n cost account bank-conf ncb
              (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
          (p "merc" "bank-conf-commit" z-1
            (hash n (hash ncb bank-conf))) (p "merc" "cost" z-1 cost)
          (p "merc" "n" z-1 n) (p "merc" "ncm" z-1 ncm)
          (p "merc" "item" z-1 item)
          (p "merc" "merc-conf" z-1 merc-conf)
          (p "merc" "mtr" z-1 mtr-0) (p "merc" "c" z-1 c)
          (p "merc" "m" z-1 m) (p "merc" "b" z-1 b) (prec z-0 0 z-1 0)
          (prec z-1 1 z 0) (non (privk "enc" m)) (non (privk "sig" c))
          (non (privk "sig" m)) (non (privk "sig" b)) (uniq-at btr z 1)
          (uniq-at mtr-0 z-1 1) (uniq-at ncm z-0 0) (uniq-at n z-0 0)
          (uniq-at ncb z-0 0) (fact neq n ncb) (fact neq n ncm)
          (fact neq ncm ncb))
        (or
          (and (= mtr-0 mtr) (= btr-0 btr) (= mtr-1 mtr)
            (p "merc" z-1 5) (p "cust" "btr" z-0 btr)
            (p "cust" "mtr" z-0 mtr)
            (p "merc" "bank-conf-decommit" z-1 (hash ncb bank-conf))
            (p "merc" "btr" z-1 btr) (p "merc" "mtr" z-1 mtr)
            (prec z 1 z-1 2) (prec z-1 3 z-0 1) (prec z-1 4 z-0 2)
            (uniq-at mtr z-1 1))
          (exists ((z-2 strd))
            (and (= btr-0 btr) (= mtr-1 mtr) (p "merc" z-2 5)
              (p "cust" "btr" z-0 btr) (p "cust" "mtr" z-0 mtr)
              (p "merc" "for-bank" z-2
                (enc n cost account bank-conf ncb
                  (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
              (p "merc" "bank-conf-commit" z-2
                (hash n (hash ncb bank-conf)))
              (p "merc" "bank-conf-decommit" z-2 (hash ncb bank-conf))
              (p "merc" "cost" z-2 cost) (p "merc" "n" z-2 n)
              (p "merc" "ncm" z-2 ncm) (p "merc" "item" z-2 item)
              (p "merc" "merc-conf" z-2 merc-conf)
              (p "merc" "btr" z-2 btr) (p "merc" "mtr" z-2 mtr)
              (p "merc" "c" z-2 c) (p "merc" "m" z-2 m)
              (p "merc" "b" z-2 b) (prec z 1 z-2 2) (prec z-0 0 z-2 0)
              (prec z-2 1 z 0) (prec z-2 3 z-0 1) (prec z-2 4 z-0 2)
              (uniq-at mtr z-2 1)))
          (exists ((z-2 strd))
            (and (= mtr-1 mtr-0) (p "bank" z-2 2) (p "merc" z-1 5)
              (p "cust" "mtr" z-0 mtr-0)
              (p "bank" "merc-conf-decommit" z-2
                (hash ncm item merc-conf))
              (p "bank" "account" z-2 account)
              (p "bank" "cost" z-2 cost) (p "bank" "n" z-2 n)
              (p "bank" "ncb" z-2 ncb)
              (p "bank" "bank-conf" z-2 bank-conf)
              (p "bank" "btr" z-2 btr-0) (p "bank" "mtr" z-2 mtr-0)
              (p "bank" "c" z-2 c) (p "bank" "m" z-2 m)
              (p "bank" "b" z-2 b)
              (p "merc" "bank-conf-decommit" z-1 (hash ncb bank-conf))
              (p "merc" "btr" z-1 btr-0) (prec z-2 1 z-1 2)
              (prec z-1 1 z-2 0) (prec z-1 3 z-0 1) (prec z-1 4 z-0 2)
              (uniq-at btr-0 z-2 1)))
          (exists ((z-2 z-3 strd))
            (and (p "bank" z-2 2) (p "merc" z-3 5)
              (p "bank" "merc-conf-decommit" z-2
                (hash ncm item merc-conf))
              (p "bank" "account" z-2 account)
              (p "bank" "cost" z-2 cost) (p "bank" "n" z-2 n)
              (p "bank" "ncb" z-2 ncb)
              (p "bank" "bank-conf" z-2 bank-conf)
              (p "bank" "btr" z-2 btr-0) (p "bank" "mtr" z-2 mtr-1)
              (p "bank" "c" z-2 c) (p "bank" "m" z-2 m)
              (p "bank" "b" z-2 b)
              (p "merc" "for-bank" z-3
                (enc n cost account bank-conf ncb
                  (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
              (p "merc" "bank-conf-commit" z-3
                (hash n (hash ncb bank-conf)))
              (p "merc" "bank-conf-decommit" z-3 (hash ncb bank-conf))
              (p "merc" "cost" z-3 cost) (p "merc" "n" z-3 n)
              (p "merc" "ncm" z-3 ncm) (p "merc" "item" z-3 item)
              (p "merc" "merc-conf" z-3 merc-conf)
              (p "merc" "btr" z-3 btr-0) (p "merc" "mtr" z-3 mtr-1)
              (p "merc" "c" z-3 c) (p "merc" "m" z-3 m)
              (p "merc" "b" z-3 b) (prec z-0 0 z-3 0) (prec z-2 1 z-3 2)
              (prec z-3 1 z-2 0) (prec z-3 3 z-0 1) (prec z-3 4 z-0 2)
              (uniq-at mtr-1 z-3 1) (uniq-at btr-0 z-2 1)))))))
  (operation encryption-test (displaced 3 4 merc 5)
    (sign
      (mconf (hash c m b n item cost (hash n (hash ncb bank-conf)))
        btr-0 mtr-0) (privk "sig" m)) (1 2))
  (strand-map 0 1 2 3)
  (traces
    ((recv
       (enc
         (payreq c m b (hash cost n) (hash ncm item merc-conf) mtr
           (cat
             (sign
               (order c m b cost
                 (enc n cost account bank-conf ncb
                   (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
               (privk "sig" c))
             (enc n cost account bank-conf ncb
               (hash n (hash ncm item merc-conf)) (pubk "enc" b))))
         (pubk "enc" b)))
      (send
        (enc (hash ncb bank-conf)
          (sign
            (bconf
              (hash c m b n cost (hash n (hash ncm item merc-conf))) btr
              mtr) (privk "sig" b)) (pubk "enc" m))))
    ((send
       (enc n cost item merc-conf ncm (hash n (hash ncb bank-conf))
         (sign
           (order c m b cost
             (enc n cost account bank-conf ncb
               (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
           (privk "sig" c)) (pubk "enc" m)))
      (recv
        (sign
          (bconf (hash c m b n cost (hash n (hash ncm item merc-conf)))
            btr-0 mtr-0) (privk "sig" b)))
      (recv
        (sign
          (mconf (hash c m b n item cost (hash n (hash ncb bank-conf)))
            btr-0 mtr-0) (privk "sig" m))))
    ((recv
       (enc
         (payreq c m b (hash cost n) (hash ncm item merc-conf) mtr-0
           (cat
             (sign
               (order c m b cost
                 (enc n cost account bank-conf ncb
                   (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
               (privk "sig" c))
             (enc n cost account bank-conf ncb
               (hash n (hash ncm item merc-conf)) (pubk "enc" b))))
         (pubk "enc" b)))
      (send
        (enc (hash ncb bank-conf)
          (sign
            (bconf
              (hash c m b n cost (hash n (hash ncm item merc-conf)))
              btr-0 mtr-0) (privk "sig" b)) (pubk "enc" m))))
    ((recv
       (enc n cost item merc-conf ncm (hash n (hash ncb bank-conf))
         (sign
           (order c m b cost
             (enc n cost account bank-conf ncb
               (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
           (privk "sig" c)) (pubk "enc" m)))
      (send
        (enc
          (payreq c m b (hash cost n) (hash ncm item merc-conf) mtr-0
            (cat
              (sign
                (order c m b cost
                  (enc n cost account bank-conf ncb
                    (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
                (privk "sig" c))
              (enc n cost account bank-conf ncb
                (hash n (hash ncm item merc-conf)) (pubk "enc" b))))
          (pubk "enc" b)))
      (recv
        (enc (hash ncb bank-conf)
          (sign
            (bconf
              (hash c m b n cost (hash n (hash ncm item merc-conf)))
              btr-0 mtr-0) (privk "sig" b)) (pubk "enc" m)))
      (send
        (sign
          (bconf (hash c m b n cost (hash n (hash ncm item merc-conf)))
            btr-0 mtr-0) (privk "sig" b)))
      (send
        (sign
          (mconf (hash c m b n item cost (hash n (hash ncb bank-conf)))
            btr-0 mtr-0) (privk "sig" m)))))
  (label 39)
  (parent 34)
  (realized)
  (shape)
  (satisfies yes)
  (maps
    ((0 1 3)
      ((account account) (cost cost) (n n) (ncb ncb) (ncm ncm)
        (item item) (bank-conf bank-conf) (btr btr) (mtr mtr)
        (merc-conf merc-conf) (mtr-0 mtr-0) (btr-0 btr-0) (mtr-1 mtr-0)
        (c c) (m m) (b b))))
  (origs (mtr-0 (3 1)) (btr-0 (2 1)) (ncb (1 0)) (n (1 0)) (ncm (1 0))
    (btr (0 1))))

(defskeleton minipay
  (vars (account acct) (cost amount) (n ncb ncm data) (item merchandise)
    (bank-conf btr mtr merc-conf mtr-0 btr-0 mtr-1 text) (c m b name))
  (defstrand bank 2 (merc-conf-decommit (hash ncm item merc-conf))
    (account account) (cost cost) (n n) (ncb ncb) (bank-conf bank-conf)
    (btr btr) (mtr mtr) (c c) (m m) (b b))
  (defstrand cust 3 (account account) (cost cost) (n n) (ncb ncb)
    (ncm ncm) (item item) (merc-conf merc-conf) (bank-conf bank-conf)
    (btr btr-0) (mtr mtr-1) (c c) (m m) (b b))
  (defstrand merc 2
    (for-bank
      (enc n cost account bank-conf ncb
        (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
    (bank-conf-commit (hash n (hash ncb bank-conf))) (cost cost) (n n)
    (ncm ncm) (item item) (merc-conf merc-conf) (mtr mtr-0) (c c) (m m)
    (b b))
  (defstrand bank 2 (merc-conf-decommit (hash ncm item merc-conf))
    (account account) (cost cost) (n n) (ncb ncb) (bank-conf bank-conf)
    (btr btr-0) (mtr mtr-1) (c c) (m m) (b b))
  (defstrand merc 4
    (for-bank
      (enc n cost account bank-conf ncb
        (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
    (bank-conf-commit (hash n (hash ncb bank-conf)))
    (bank-conf-decommit (hash ncb bank-conf)) (cost cost) (n n)
    (ncm ncm) (item item) (merc-conf merc-conf) (btr btr-0) (mtr mtr-1)
    (c c) (m m) (b b))
  (precedes ((1 0) (2 0)) ((1 0) (4 0)) ((2 1) (0 0)) ((2 1) (3 0))
    ((3 1) (4 2)) ((4 1) (3 0)) ((4 3) (1 1)))
  (non-orig (privk "enc" m) (privk "sig" c) (privk "sig" m)
    (privk "sig" b))
  (uniq-orig n ncb ncm btr mtr-0 btr-0 mtr-1)
  (facts (neq ncm ncb) (neq n ncm) (neq n ncb))
  (goals
    (forall
      ((account acct) (cost amount) (n ncb ncm data) (item merchandise)
        (bank-conf btr mtr merc-conf mtr-0 btr-0 mtr-1 text)
        (c m b name) (z z-0 z-1 strd))
      (implies
        (and (p "bank" z 2) (p "cust" z-0 3) (p "merc" z-1 2)
          (p "bank" "merc-conf-decommit" z (hash ncm item merc-conf))
          (p "bank" "account" z account) (p "bank" "cost" z cost)
          (p "bank" "n" z n) (p "bank" "ncb" z ncb)
          (p "bank" "bank-conf" z bank-conf) (p "bank" "btr" z btr)
          (p "bank" "mtr" z mtr) (p "bank" "c" z c) (p "bank" "m" z m)
          (p "bank" "b" z b) (p "cust" "account" z-0 account)
          (p "cust" "cost" z-0 cost) (p "cust" "n" z-0 n)
          (p "cust" "ncb" z-0 ncb) (p "cust" "ncm" z-0 ncm)
          (p "cust" "item" z-0 item)
          (p "cust" "merc-conf" z-0 merc-conf)
          (p "cust" "bank-conf" z-0 bank-conf)
          (p "cust" "btr" z-0 btr-0) (p "cust" "mtr" z-0 mtr-1)
          (p "cust" "c" z-0 c) (p "cust" "m" z-0 m) (p "cust" "b" z-0 b)
          (p "merc" "for-bank" z-1
            (enc n cost account bank-conf ncb
              (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
          (p "merc" "bank-conf-commit" z-1
            (hash n (hash ncb bank-conf))) (p "merc" "cost" z-1 cost)
          (p "merc" "n" z-1 n) (p "merc" "ncm" z-1 ncm)
          (p "merc" "item" z-1 item)
          (p "merc" "merc-conf" z-1 merc-conf)
          (p "merc" "mtr" z-1 mtr-0) (p "merc" "c" z-1 c)
          (p "merc" "m" z-1 m) (p "merc" "b" z-1 b) (prec z-0 0 z-1 0)
          (prec z-1 1 z 0) (non (privk "enc" m)) (non (privk "sig" c))
          (non (privk "sig" m)) (non (privk "sig" b)) (uniq-at btr z 1)
          (uniq-at mtr-0 z-1 1) (uniq-at ncm z-0 0) (uniq-at n z-0 0)
          (uniq-at ncb z-0 0) (fact neq n ncb) (fact neq n ncm)
          (fact neq ncm ncb))
        (or
          (and (= mtr-0 mtr) (= btr-0 btr) (= mtr-1 mtr)
            (p "merc" z-1 5) (p "cust" "btr" z-0 btr)
            (p "cust" "mtr" z-0 mtr)
            (p "merc" "bank-conf-decommit" z-1 (hash ncb bank-conf))
            (p "merc" "btr" z-1 btr) (p "merc" "mtr" z-1 mtr)
            (prec z 1 z-1 2) (prec z-1 3 z-0 1) (prec z-1 4 z-0 2)
            (uniq-at mtr z-1 1))
          (exists ((z-2 strd))
            (and (= btr-0 btr) (= mtr-1 mtr) (p "merc" z-2 5)
              (p "cust" "btr" z-0 btr) (p "cust" "mtr" z-0 mtr)
              (p "merc" "for-bank" z-2
                (enc n cost account bank-conf ncb
                  (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
              (p "merc" "bank-conf-commit" z-2
                (hash n (hash ncb bank-conf)))
              (p "merc" "bank-conf-decommit" z-2 (hash ncb bank-conf))
              (p "merc" "cost" z-2 cost) (p "merc" "n" z-2 n)
              (p "merc" "ncm" z-2 ncm) (p "merc" "item" z-2 item)
              (p "merc" "merc-conf" z-2 merc-conf)
              (p "merc" "btr" z-2 btr) (p "merc" "mtr" z-2 mtr)
              (p "merc" "c" z-2 c) (p "merc" "m" z-2 m)
              (p "merc" "b" z-2 b) (prec z 1 z-2 2) (prec z-0 0 z-2 0)
              (prec z-2 1 z 0) (prec z-2 3 z-0 1) (prec z-2 4 z-0 2)
              (uniq-at mtr z-2 1)))
          (exists ((z-2 strd))
            (and (= mtr-1 mtr-0) (p "bank" z-2 2) (p "merc" z-1 5)
              (p "cust" "mtr" z-0 mtr-0)
              (p "bank" "merc-conf-decommit" z-2
                (hash ncm item merc-conf))
              (p "bank" "account" z-2 account)
              (p "bank" "cost" z-2 cost) (p "bank" "n" z-2 n)
              (p "bank" "ncb" z-2 ncb)
              (p "bank" "bank-conf" z-2 bank-conf)
              (p "bank" "btr" z-2 btr-0) (p "bank" "mtr" z-2 mtr-0)
              (p "bank" "c" z-2 c) (p "bank" "m" z-2 m)
              (p "bank" "b" z-2 b)
              (p "merc" "bank-conf-decommit" z-1 (hash ncb bank-conf))
              (p "merc" "btr" z-1 btr-0) (prec z-2 1 z-1 2)
              (prec z-1 1 z-2 0) (prec z-1 3 z-0 1) (prec z-1 4 z-0 2)
              (uniq-at btr-0 z-2 1)))
          (exists ((z-2 z-3 strd))
            (and (p "bank" z-2 2) (p "merc" z-3 5)
              (p "bank" "merc-conf-decommit" z-2
                (hash ncm item merc-conf))
              (p "bank" "account" z-2 account)
              (p "bank" "cost" z-2 cost) (p "bank" "n" z-2 n)
              (p "bank" "ncb" z-2 ncb)
              (p "bank" "bank-conf" z-2 bank-conf)
              (p "bank" "btr" z-2 btr-0) (p "bank" "mtr" z-2 mtr-1)
              (p "bank" "c" z-2 c) (p "bank" "m" z-2 m)
              (p "bank" "b" z-2 b)
              (p "merc" "for-bank" z-3
                (enc n cost account bank-conf ncb
                  (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
              (p "merc" "bank-conf-commit" z-3
                (hash n (hash ncb bank-conf)))
              (p "merc" "bank-conf-decommit" z-3 (hash ncb bank-conf))
              (p "merc" "cost" z-3 cost) (p "merc" "n" z-3 n)
              (p "merc" "ncm" z-3 ncm) (p "merc" "item" z-3 item)
              (p "merc" "merc-conf" z-3 merc-conf)
              (p "merc" "btr" z-3 btr-0) (p "merc" "mtr" z-3 mtr-1)
              (p "merc" "c" z-3 c) (p "merc" "m" z-3 m)
              (p "merc" "b" z-3 b) (prec z-0 0 z-3 0) (prec z-2 1 z-3 2)
              (prec z-3 1 z-2 0) (prec z-3 3 z-0 1) (prec z-3 4 z-0 2)
              (uniq-at mtr-1 z-3 1) (uniq-at btr-0 z-2 1)))))))
  (operation nonce-test
    (contracted
      (for-bank
        (enc n cost account bank-conf ncb
          (hash n (hash ncm item merc-conf)) (pubk "enc" b)))) ncm (4 0)
    (enc n cost item merc-conf ncm (hash n (hash ncb bank-conf))
      (sign
        (order c m b cost
          (enc n cost account bank-conf ncb
            (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
        (privk "sig" c)) (pubk "enc" m)))
  (strand-map 0 1 2 3 4)
  (traces
    ((recv
       (enc
         (payreq c m b (hash cost n) (hash ncm item merc-conf) mtr
           (cat
             (sign
               (order c m b cost
                 (enc n cost account bank-conf ncb
                   (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
               (privk "sig" c))
             (enc n cost account bank-conf ncb
               (hash n (hash ncm item merc-conf)) (pubk "enc" b))))
         (pubk "enc" b)))
      (send
        (enc (hash ncb bank-conf)
          (sign
            (bconf
              (hash c m b n cost (hash n (hash ncm item merc-conf))) btr
              mtr) (privk "sig" b)) (pubk "enc" m))))
    ((send
       (enc n cost item merc-conf ncm (hash n (hash ncb bank-conf))
         (sign
           (order c m b cost
             (enc n cost account bank-conf ncb
               (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
           (privk "sig" c)) (pubk "enc" m)))
      (recv
        (sign
          (bconf (hash c m b n cost (hash n (hash ncm item merc-conf)))
            btr-0 mtr-1) (privk "sig" b)))
      (recv
        (sign
          (mconf (hash c m b n item cost (hash n (hash ncb bank-conf)))
            btr-0 mtr-1) (privk "sig" m))))
    ((recv
       (enc n cost item merc-conf ncm (hash n (hash ncb bank-conf))
         (sign
           (order c m b cost
             (enc n cost account bank-conf ncb
               (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
           (privk "sig" c)) (pubk "enc" m)))
      (send
        (enc
          (payreq c m b (hash cost n) (hash ncm item merc-conf) mtr-0
            (cat
              (sign
                (order c m b cost
                  (enc n cost account bank-conf ncb
                    (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
                (privk "sig" c))
              (enc n cost account bank-conf ncb
                (hash n (hash ncm item merc-conf)) (pubk "enc" b))))
          (pubk "enc" b))))
    ((recv
       (enc
         (payreq c m b (hash cost n) (hash ncm item merc-conf) mtr-1
           (cat
             (sign
               (order c m b cost
                 (enc n cost account bank-conf ncb
                   (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
               (privk "sig" c))
             (enc n cost account bank-conf ncb
               (hash n (hash ncm item merc-conf)) (pubk "enc" b))))
         (pubk "enc" b)))
      (send
        (enc (hash ncb bank-conf)
          (sign
            (bconf
              (hash c m b n cost (hash n (hash ncm item merc-conf)))
              btr-0 mtr-1) (privk "sig" b)) (pubk "enc" m))))
    ((recv
       (enc n cost item merc-conf ncm (hash n (hash ncb bank-conf))
         (sign
           (order c m b cost
             (enc n cost account bank-conf ncb
               (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
           (privk "sig" c)) (pubk "enc" m)))
      (send
        (enc
          (payreq c m b (hash cost n) (hash ncm item merc-conf) mtr-1
            (cat
              (sign
                (order c m b cost
                  (enc n cost account bank-conf ncb
                    (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
                (privk "sig" c))
              (enc n cost account bank-conf ncb
                (hash n (hash ncm item merc-conf)) (pubk "enc" b))))
          (pubk "enc" b)))
      (recv
        (enc (hash ncb bank-conf)
          (sign
            (bconf
              (hash c m b n cost (hash n (hash ncm item merc-conf)))
              btr-0 mtr-1) (privk "sig" b)) (pubk "enc" m)))
      (send
        (sign
          (bconf (hash c m b n cost (hash n (hash ncm item merc-conf)))
            btr-0 mtr-1) (privk "sig" b)))))
  (label 40)
  (parent 35)
  (unrealized (1 2))
  (maps
    ((0 1 2)
      ((account account) (cost cost) (n n) (ncb ncb) (ncm ncm)
        (item item) (bank-conf bank-conf) (btr btr) (mtr mtr)
        (merc-conf merc-conf) (mtr-0 mtr-0) (btr-0 btr-0) (mtr-1 mtr-1)
        (c c) (m m) (b b))))
  (comment "1 in cohort - 1 not yet seen"))

(defskeleton minipay
  (vars (account acct) (cost amount) (n ncb ncm data) (item merchandise)
    (bank-conf btr mtr btr-0 mtr-0 mtr-1 merc-conf text) (c m b name))
  (defstrand bank 2 (merc-conf-decommit (hash ncm item merc-conf))
    (account account) (cost cost) (n n) (ncb ncb) (bank-conf bank-conf)
    (btr btr) (mtr mtr) (c c) (m m) (b b))
  (defstrand cust 3 (account account) (cost cost) (n n) (ncb ncb)
    (ncm ncm) (item item) (merc-conf merc-conf) (bank-conf bank-conf)
    (btr btr-0) (mtr mtr-0) (c c) (m m) (b b))
  (defstrand bank 2 (merc-conf-decommit (hash ncm item merc-conf))
    (account account) (cost cost) (n n) (ncb ncb) (bank-conf bank-conf)
    (btr btr-0) (mtr mtr-0) (c c) (m m) (b b))
  (defstrand merc 2
    (for-bank
      (enc n cost account bank-conf ncb
        (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
    (bank-conf-commit (hash n (hash ncb bank-conf))) (cost cost) (n n)
    (ncm ncm) (item item) (merc-conf merc-conf) (mtr mtr-1) (c c) (m m)
    (b b))
  (defstrand merc 5
    (for-bank
      (enc n cost account bank-conf ncb
        (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
    (bank-conf-commit (hash n (hash ncb bank-conf)))
    (bank-conf-decommit (hash ncb bank-conf)) (cost cost) (n n)
    (ncm ncm) (item item) (merc-conf merc-conf) (btr btr-0) (mtr mtr-0)
    (c c) (m m) (b b))
  (precedes ((1 0) (3 0)) ((1 0) (4 0)) ((2 1) (4 2)) ((3 1) (2 0))
    ((4 1) (0 0)) ((4 1) (2 0)) ((4 3) (1 1)) ((4 4) (1 2)))
  (non-orig (privk "enc" m) (privk "sig" c) (privk "sig" m)
    (privk "sig" b))
  (uniq-orig n ncb ncm btr btr-0 mtr-0 mtr-1)
  (facts (neq ncm ncb) (neq n ncm) (neq n ncb))
  (goals
    (forall
      ((account acct) (cost amount) (n ncb ncm data) (item merchandise)
        (bank-conf btr mtr merc-conf mtr-0 btr-0 mtr-1 text)
        (c m b name) (z z-0 z-1 strd))
      (implies
        (and (p "bank" z 2) (p "cust" z-0 3) (p "merc" z-1 2)
          (p "bank" "merc-conf-decommit" z (hash ncm item merc-conf))
          (p "bank" "account" z account) (p "bank" "cost" z cost)
          (p "bank" "n" z n) (p "bank" "ncb" z ncb)
          (p "bank" "bank-conf" z bank-conf) (p "bank" "btr" z btr)
          (p "bank" "mtr" z mtr) (p "bank" "c" z c) (p "bank" "m" z m)
          (p "bank" "b" z b) (p "cust" "account" z-0 account)
          (p "cust" "cost" z-0 cost) (p "cust" "n" z-0 n)
          (p "cust" "ncb" z-0 ncb) (p "cust" "ncm" z-0 ncm)
          (p "cust" "item" z-0 item)
          (p "cust" "merc-conf" z-0 merc-conf)
          (p "cust" "bank-conf" z-0 bank-conf)
          (p "cust" "btr" z-0 btr-0) (p "cust" "mtr" z-0 mtr-1)
          (p "cust" "c" z-0 c) (p "cust" "m" z-0 m) (p "cust" "b" z-0 b)
          (p "merc" "for-bank" z-1
            (enc n cost account bank-conf ncb
              (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
          (p "merc" "bank-conf-commit" z-1
            (hash n (hash ncb bank-conf))) (p "merc" "cost" z-1 cost)
          (p "merc" "n" z-1 n) (p "merc" "ncm" z-1 ncm)
          (p "merc" "item" z-1 item)
          (p "merc" "merc-conf" z-1 merc-conf)
          (p "merc" "mtr" z-1 mtr-0) (p "merc" "c" z-1 c)
          (p "merc" "m" z-1 m) (p "merc" "b" z-1 b) (prec z-0 0 z-1 0)
          (prec z-1 1 z 0) (non (privk "enc" m)) (non (privk "sig" c))
          (non (privk "sig" m)) (non (privk "sig" b)) (uniq-at btr z 1)
          (uniq-at mtr-0 z-1 1) (uniq-at ncm z-0 0) (uniq-at n z-0 0)
          (uniq-at ncb z-0 0) (fact neq n ncb) (fact neq n ncm)
          (fact neq ncm ncb))
        (or
          (and (= mtr-0 mtr) (= btr-0 btr) (= mtr-1 mtr)
            (p "merc" z-1 5) (p "cust" "btr" z-0 btr)
            (p "cust" "mtr" z-0 mtr)
            (p "merc" "bank-conf-decommit" z-1 (hash ncb bank-conf))
            (p "merc" "btr" z-1 btr) (p "merc" "mtr" z-1 mtr)
            (prec z 1 z-1 2) (prec z-1 3 z-0 1) (prec z-1 4 z-0 2)
            (uniq-at mtr z-1 1))
          (exists ((z-2 strd))
            (and (= btr-0 btr) (= mtr-1 mtr) (p "merc" z-2 5)
              (p "cust" "btr" z-0 btr) (p "cust" "mtr" z-0 mtr)
              (p "merc" "for-bank" z-2
                (enc n cost account bank-conf ncb
                  (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
              (p "merc" "bank-conf-commit" z-2
                (hash n (hash ncb bank-conf)))
              (p "merc" "bank-conf-decommit" z-2 (hash ncb bank-conf))
              (p "merc" "cost" z-2 cost) (p "merc" "n" z-2 n)
              (p "merc" "ncm" z-2 ncm) (p "merc" "item" z-2 item)
              (p "merc" "merc-conf" z-2 merc-conf)
              (p "merc" "btr" z-2 btr) (p "merc" "mtr" z-2 mtr)
              (p "merc" "c" z-2 c) (p "merc" "m" z-2 m)
              (p "merc" "b" z-2 b) (prec z 1 z-2 2) (prec z-0 0 z-2 0)
              (prec z-2 1 z 0) (prec z-2 3 z-0 1) (prec z-2 4 z-0 2)
              (uniq-at mtr z-2 1)))
          (exists ((z-2 strd))
            (and (= mtr-1 mtr-0) (p "bank" z-2 2) (p "merc" z-1 5)
              (p "cust" "mtr" z-0 mtr-0)
              (p "bank" "merc-conf-decommit" z-2
                (hash ncm item merc-conf))
              (p "bank" "account" z-2 account)
              (p "bank" "cost" z-2 cost) (p "bank" "n" z-2 n)
              (p "bank" "ncb" z-2 ncb)
              (p "bank" "bank-conf" z-2 bank-conf)
              (p "bank" "btr" z-2 btr-0) (p "bank" "mtr" z-2 mtr-0)
              (p "bank" "c" z-2 c) (p "bank" "m" z-2 m)
              (p "bank" "b" z-2 b)
              (p "merc" "bank-conf-decommit" z-1 (hash ncb bank-conf))
              (p "merc" "btr" z-1 btr-0) (prec z-2 1 z-1 2)
              (prec z-1 1 z-2 0) (prec z-1 3 z-0 1) (prec z-1 4 z-0 2)
              (uniq-at btr-0 z-2 1)))
          (exists ((z-2 z-3 strd))
            (and (p "bank" z-2 2) (p "merc" z-3 5)
              (p "bank" "merc-conf-decommit" z-2
                (hash ncm item merc-conf))
              (p "bank" "account" z-2 account)
              (p "bank" "cost" z-2 cost) (p "bank" "n" z-2 n)
              (p "bank" "ncb" z-2 ncb)
              (p "bank" "bank-conf" z-2 bank-conf)
              (p "bank" "btr" z-2 btr-0) (p "bank" "mtr" z-2 mtr-1)
              (p "bank" "c" z-2 c) (p "bank" "m" z-2 m)
              (p "bank" "b" z-2 b)
              (p "merc" "for-bank" z-3
                (enc n cost account bank-conf ncb
                  (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
              (p "merc" "bank-conf-commit" z-3
                (hash n (hash ncb bank-conf)))
              (p "merc" "bank-conf-decommit" z-3 (hash ncb bank-conf))
              (p "merc" "cost" z-3 cost) (p "merc" "n" z-3 n)
              (p "merc" "ncm" z-3 ncm) (p "merc" "item" z-3 item)
              (p "merc" "merc-conf" z-3 merc-conf)
              (p "merc" "btr" z-3 btr-0) (p "merc" "mtr" z-3 mtr-1)
              (p "merc" "c" z-3 c) (p "merc" "m" z-3 m)
              (p "merc" "b" z-3 b) (prec z-0 0 z-3 0) (prec z-2 1 z-3 2)
              (prec z-3 1 z-2 0) (prec z-3 3 z-0 1) (prec z-3 4 z-0 2)
              (uniq-at mtr-1 z-3 1) (uniq-at btr-0 z-2 1)))))))
  (operation encryption-test (displaced 4 5 merc 5)
    (sign
      (mconf (hash c m b n item cost (hash n (hash ncb bank-conf)))
        btr-0 mtr-0) (privk "sig" m)) (1 2))
  (strand-map 0 1 2 3 4)
  (traces
    ((recv
       (enc
         (payreq c m b (hash cost n) (hash ncm item merc-conf) mtr
           (cat
             (sign
               (order c m b cost
                 (enc n cost account bank-conf ncb
                   (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
               (privk "sig" c))
             (enc n cost account bank-conf ncb
               (hash n (hash ncm item merc-conf)) (pubk "enc" b))))
         (pubk "enc" b)))
      (send
        (enc (hash ncb bank-conf)
          (sign
            (bconf
              (hash c m b n cost (hash n (hash ncm item merc-conf))) btr
              mtr) (privk "sig" b)) (pubk "enc" m))))
    ((send
       (enc n cost item merc-conf ncm (hash n (hash ncb bank-conf))
         (sign
           (order c m b cost
             (enc n cost account bank-conf ncb
               (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
           (privk "sig" c)) (pubk "enc" m)))
      (recv
        (sign
          (bconf (hash c m b n cost (hash n (hash ncm item merc-conf)))
            btr-0 mtr-0) (privk "sig" b)))
      (recv
        (sign
          (mconf (hash c m b n item cost (hash n (hash ncb bank-conf)))
            btr-0 mtr-0) (privk "sig" m))))
    ((recv
       (enc
         (payreq c m b (hash cost n) (hash ncm item merc-conf) mtr-0
           (cat
             (sign
               (order c m b cost
                 (enc n cost account bank-conf ncb
                   (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
               (privk "sig" c))
             (enc n cost account bank-conf ncb
               (hash n (hash ncm item merc-conf)) (pubk "enc" b))))
         (pubk "enc" b)))
      (send
        (enc (hash ncb bank-conf)
          (sign
            (bconf
              (hash c m b n cost (hash n (hash ncm item merc-conf)))
              btr-0 mtr-0) (privk "sig" b)) (pubk "enc" m))))
    ((recv
       (enc n cost item merc-conf ncm (hash n (hash ncb bank-conf))
         (sign
           (order c m b cost
             (enc n cost account bank-conf ncb
               (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
           (privk "sig" c)) (pubk "enc" m)))
      (send
        (enc
          (payreq c m b (hash cost n) (hash ncm item merc-conf) mtr-1
            (cat
              (sign
                (order c m b cost
                  (enc n cost account bank-conf ncb
                    (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
                (privk "sig" c))
              (enc n cost account bank-conf ncb
                (hash n (hash ncm item merc-conf)) (pubk "enc" b))))
          (pubk "enc" b))))
    ((recv
       (enc n cost item merc-conf ncm (hash n (hash ncb bank-conf))
         (sign
           (order c m b cost
             (enc n cost account bank-conf ncb
               (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
           (privk "sig" c)) (pubk "enc" m)))
      (send
        (enc
          (payreq c m b (hash cost n) (hash ncm item merc-conf) mtr-0
            (cat
              (sign
                (order c m b cost
                  (enc n cost account bank-conf ncb
                    (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
                (privk "sig" c))
              (enc n cost account bank-conf ncb
                (hash n (hash ncm item merc-conf)) (pubk "enc" b))))
          (pubk "enc" b)))
      (recv
        (enc (hash ncb bank-conf)
          (sign
            (bconf
              (hash c m b n cost (hash n (hash ncm item merc-conf)))
              btr-0 mtr-0) (privk "sig" b)) (pubk "enc" m)))
      (send
        (sign
          (bconf (hash c m b n cost (hash n (hash ncm item merc-conf)))
            btr-0 mtr-0) (privk "sig" b)))
      (send
        (sign
          (mconf (hash c m b n item cost (hash n (hash ncb bank-conf)))
            btr-0 mtr-0) (privk "sig" m)))))
  (label 41)
  (parent 36)
  (realized)
  (seen 39)
  (seen-ops (39 (homomorphism-check 0 1 2 4)))
  (satisfies yes)
  (maps
    ((0 1 4)
      ((account account) (cost cost) (n n) (ncb ncb) (ncm ncm)
        (item item) (bank-conf bank-conf) (btr btr) (mtr mtr)
        (merc-conf merc-conf) (mtr-0 mtr-0) (btr-0 btr-0) (mtr-1 mtr-0)
        (c c) (m m) (b b))))
  (origs (mtr-0 (4 1)) (mtr-1 (3 1)) (btr-0 (2 1)) (ncb (1 0)) (n (1 0))
    (ncm (1 0)) (btr (0 1))))

(defskeleton minipay
  (vars (account acct) (cost amount) (n ncb ncm data) (item merchandise)
    (bank-conf btr mtr mtr-0 btr-0 mtr-1 merc-conf text) (c m b name))
  (defstrand bank 2 (merc-conf-decommit (hash ncm item merc-conf))
    (account account) (cost cost) (n n) (ncb ncb) (bank-conf bank-conf)
    (btr btr) (mtr mtr) (c c) (m m) (b b))
  (defstrand cust 3 (account account) (cost cost) (n n) (ncb ncb)
    (ncm ncm) (item item) (merc-conf merc-conf) (bank-conf bank-conf)
    (btr btr-0) (mtr mtr-1) (c c) (m m) (b b))
  (defstrand merc 2
    (for-bank
      (enc n cost account bank-conf ncb
        (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
    (bank-conf-commit (hash n (hash ncb bank-conf))) (cost cost) (n n)
    (ncm ncm) (item item) (merc-conf merc-conf) (mtr mtr-0) (c c) (m m)
    (b b))
  (defstrand bank 2 (merc-conf-decommit (hash ncm item merc-conf))
    (account account) (cost cost) (n n) (ncb ncb) (bank-conf bank-conf)
    (btr btr-0) (mtr mtr-1) (c c) (m m) (b b))
  (defstrand merc 5
    (for-bank
      (enc n cost account bank-conf ncb
        (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
    (bank-conf-commit (hash n (hash ncb bank-conf)))
    (bank-conf-decommit (hash ncb bank-conf)) (cost cost) (n n)
    (ncm ncm) (item item) (merc-conf merc-conf) (btr btr-0) (mtr mtr-1)
    (c c) (m m) (b b))
  (precedes ((1 0) (2 0)) ((1 0) (4 0)) ((2 1) (0 0)) ((3 1) (4 2))
    ((4 1) (3 0)) ((4 3) (1 1)) ((4 4) (1 2)))
  (non-orig (privk "enc" m) (privk "sig" c) (privk "sig" m)
    (privk "sig" b))
  (uniq-orig n ncb ncm btr mtr-0 btr-0 mtr-1)
  (facts (neq ncm ncb) (neq n ncm) (neq n ncb))
  (goals
    (forall
      ((account acct) (cost amount) (n ncb ncm data) (item merchandise)
        (bank-conf btr mtr merc-conf mtr-0 btr-0 mtr-1 text)
        (c m b name) (z z-0 z-1 strd))
      (implies
        (and (p "bank" z 2) (p "cust" z-0 3) (p "merc" z-1 2)
          (p "bank" "merc-conf-decommit" z (hash ncm item merc-conf))
          (p "bank" "account" z account) (p "bank" "cost" z cost)
          (p "bank" "n" z n) (p "bank" "ncb" z ncb)
          (p "bank" "bank-conf" z bank-conf) (p "bank" "btr" z btr)
          (p "bank" "mtr" z mtr) (p "bank" "c" z c) (p "bank" "m" z m)
          (p "bank" "b" z b) (p "cust" "account" z-0 account)
          (p "cust" "cost" z-0 cost) (p "cust" "n" z-0 n)
          (p "cust" "ncb" z-0 ncb) (p "cust" "ncm" z-0 ncm)
          (p "cust" "item" z-0 item)
          (p "cust" "merc-conf" z-0 merc-conf)
          (p "cust" "bank-conf" z-0 bank-conf)
          (p "cust" "btr" z-0 btr-0) (p "cust" "mtr" z-0 mtr-1)
          (p "cust" "c" z-0 c) (p "cust" "m" z-0 m) (p "cust" "b" z-0 b)
          (p "merc" "for-bank" z-1
            (enc n cost account bank-conf ncb
              (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
          (p "merc" "bank-conf-commit" z-1
            (hash n (hash ncb bank-conf))) (p "merc" "cost" z-1 cost)
          (p "merc" "n" z-1 n) (p "merc" "ncm" z-1 ncm)
          (p "merc" "item" z-1 item)
          (p "merc" "merc-conf" z-1 merc-conf)
          (p "merc" "mtr" z-1 mtr-0) (p "merc" "c" z-1 c)
          (p "merc" "m" z-1 m) (p "merc" "b" z-1 b) (prec z-0 0 z-1 0)
          (prec z-1 1 z 0) (non (privk "enc" m)) (non (privk "sig" c))
          (non (privk "sig" m)) (non (privk "sig" b)) (uniq-at btr z 1)
          (uniq-at mtr-0 z-1 1) (uniq-at ncm z-0 0) (uniq-at n z-0 0)
          (uniq-at ncb z-0 0) (fact neq n ncb) (fact neq n ncm)
          (fact neq ncm ncb))
        (or
          (and (= mtr-0 mtr) (= btr-0 btr) (= mtr-1 mtr)
            (p "merc" z-1 5) (p "cust" "btr" z-0 btr)
            (p "cust" "mtr" z-0 mtr)
            (p "merc" "bank-conf-decommit" z-1 (hash ncb bank-conf))
            (p "merc" "btr" z-1 btr) (p "merc" "mtr" z-1 mtr)
            (prec z 1 z-1 2) (prec z-1 3 z-0 1) (prec z-1 4 z-0 2)
            (uniq-at mtr z-1 1))
          (exists ((z-2 strd))
            (and (= btr-0 btr) (= mtr-1 mtr) (p "merc" z-2 5)
              (p "cust" "btr" z-0 btr) (p "cust" "mtr" z-0 mtr)
              (p "merc" "for-bank" z-2
                (enc n cost account bank-conf ncb
                  (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
              (p "merc" "bank-conf-commit" z-2
                (hash n (hash ncb bank-conf)))
              (p "merc" "bank-conf-decommit" z-2 (hash ncb bank-conf))
              (p "merc" "cost" z-2 cost) (p "merc" "n" z-2 n)
              (p "merc" "ncm" z-2 ncm) (p "merc" "item" z-2 item)
              (p "merc" "merc-conf" z-2 merc-conf)
              (p "merc" "btr" z-2 btr) (p "merc" "mtr" z-2 mtr)
              (p "merc" "c" z-2 c) (p "merc" "m" z-2 m)
              (p "merc" "b" z-2 b) (prec z 1 z-2 2) (prec z-0 0 z-2 0)
              (prec z-2 1 z 0) (prec z-2 3 z-0 1) (prec z-2 4 z-0 2)
              (uniq-at mtr z-2 1)))
          (exists ((z-2 strd))
            (and (= mtr-1 mtr-0) (p "bank" z-2 2) (p "merc" z-1 5)
              (p "cust" "mtr" z-0 mtr-0)
              (p "bank" "merc-conf-decommit" z-2
                (hash ncm item merc-conf))
              (p "bank" "account" z-2 account)
              (p "bank" "cost" z-2 cost) (p "bank" "n" z-2 n)
              (p "bank" "ncb" z-2 ncb)
              (p "bank" "bank-conf" z-2 bank-conf)
              (p "bank" "btr" z-2 btr-0) (p "bank" "mtr" z-2 mtr-0)
              (p "bank" "c" z-2 c) (p "bank" "m" z-2 m)
              (p "bank" "b" z-2 b)
              (p "merc" "bank-conf-decommit" z-1 (hash ncb bank-conf))
              (p "merc" "btr" z-1 btr-0) (prec z-2 1 z-1 2)
              (prec z-1 1 z-2 0) (prec z-1 3 z-0 1) (prec z-1 4 z-0 2)
              (uniq-at btr-0 z-2 1)))
          (exists ((z-2 z-3 strd))
            (and (p "bank" z-2 2) (p "merc" z-3 5)
              (p "bank" "merc-conf-decommit" z-2
                (hash ncm item merc-conf))
              (p "bank" "account" z-2 account)
              (p "bank" "cost" z-2 cost) (p "bank" "n" z-2 n)
              (p "bank" "ncb" z-2 ncb)
              (p "bank" "bank-conf" z-2 bank-conf)
              (p "bank" "btr" z-2 btr-0) (p "bank" "mtr" z-2 mtr-1)
              (p "bank" "c" z-2 c) (p "bank" "m" z-2 m)
              (p "bank" "b" z-2 b)
              (p "merc" "for-bank" z-3
                (enc n cost account bank-conf ncb
                  (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
              (p "merc" "bank-conf-commit" z-3
                (hash n (hash ncb bank-conf)))
              (p "merc" "bank-conf-decommit" z-3 (hash ncb bank-conf))
              (p "merc" "cost" z-3 cost) (p "merc" "n" z-3 n)
              (p "merc" "ncm" z-3 ncm) (p "merc" "item" z-3 item)
              (p "merc" "merc-conf" z-3 merc-conf)
              (p "merc" "btr" z-3 btr-0) (p "merc" "mtr" z-3 mtr-1)
              (p "merc" "c" z-3 c) (p "merc" "m" z-3 m)
              (p "merc" "b" z-3 b) (prec z-0 0 z-3 0) (prec z-2 1 z-3 2)
              (prec z-3 1 z-2 0) (prec z-3 3 z-0 1) (prec z-3 4 z-0 2)
              (uniq-at mtr-1 z-3 1) (uniq-at btr-0 z-2 1)))))))
  (operation encryption-test (displaced 4 5 merc 5)
    (sign
      (mconf (hash c m b n item cost (hash n (hash ncb bank-conf)))
        btr-0 mtr-1) (privk "sig" m)) (1 2))
  (strand-map 0 1 2 3 4)
  (traces
    ((recv
       (enc
         (payreq c m b (hash cost n) (hash ncm item merc-conf) mtr
           (cat
             (sign
               (order c m b cost
                 (enc n cost account bank-conf ncb
                   (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
               (privk "sig" c))
             (enc n cost account bank-conf ncb
               (hash n (hash ncm item merc-conf)) (pubk "enc" b))))
         (pubk "enc" b)))
      (send
        (enc (hash ncb bank-conf)
          (sign
            (bconf
              (hash c m b n cost (hash n (hash ncm item merc-conf))) btr
              mtr) (privk "sig" b)) (pubk "enc" m))))
    ((send
       (enc n cost item merc-conf ncm (hash n (hash ncb bank-conf))
         (sign
           (order c m b cost
             (enc n cost account bank-conf ncb
               (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
           (privk "sig" c)) (pubk "enc" m)))
      (recv
        (sign
          (bconf (hash c m b n cost (hash n (hash ncm item merc-conf)))
            btr-0 mtr-1) (privk "sig" b)))
      (recv
        (sign
          (mconf (hash c m b n item cost (hash n (hash ncb bank-conf)))
            btr-0 mtr-1) (privk "sig" m))))
    ((recv
       (enc n cost item merc-conf ncm (hash n (hash ncb bank-conf))
         (sign
           (order c m b cost
             (enc n cost account bank-conf ncb
               (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
           (privk "sig" c)) (pubk "enc" m)))
      (send
        (enc
          (payreq c m b (hash cost n) (hash ncm item merc-conf) mtr-0
            (cat
              (sign
                (order c m b cost
                  (enc n cost account bank-conf ncb
                    (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
                (privk "sig" c))
              (enc n cost account bank-conf ncb
                (hash n (hash ncm item merc-conf)) (pubk "enc" b))))
          (pubk "enc" b))))
    ((recv
       (enc
         (payreq c m b (hash cost n) (hash ncm item merc-conf) mtr-1
           (cat
             (sign
               (order c m b cost
                 (enc n cost account bank-conf ncb
                   (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
               (privk "sig" c))
             (enc n cost account bank-conf ncb
               (hash n (hash ncm item merc-conf)) (pubk "enc" b))))
         (pubk "enc" b)))
      (send
        (enc (hash ncb bank-conf)
          (sign
            (bconf
              (hash c m b n cost (hash n (hash ncm item merc-conf)))
              btr-0 mtr-1) (privk "sig" b)) (pubk "enc" m))))
    ((recv
       (enc n cost item merc-conf ncm (hash n (hash ncb bank-conf))
         (sign
           (order c m b cost
             (enc n cost account bank-conf ncb
               (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
           (privk "sig" c)) (pubk "enc" m)))
      (send
        (enc
          (payreq c m b (hash cost n) (hash ncm item merc-conf) mtr-1
            (cat
              (sign
                (order c m b cost
                  (enc n cost account bank-conf ncb
                    (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
                (privk "sig" c))
              (enc n cost account bank-conf ncb
                (hash n (hash ncm item merc-conf)) (pubk "enc" b))))
          (pubk "enc" b)))
      (recv
        (enc (hash ncb bank-conf)
          (sign
            (bconf
              (hash c m b n cost (hash n (hash ncm item merc-conf)))
              btr-0 mtr-1) (privk "sig" b)) (pubk "enc" m)))
      (send
        (sign
          (bconf (hash c m b n cost (hash n (hash ncm item merc-conf)))
            btr-0 mtr-1) (privk "sig" b)))
      (send
        (sign
          (mconf (hash c m b n item cost (hash n (hash ncb bank-conf)))
            btr-0 mtr-1) (privk "sig" m)))))
  (label 42)
  (parent 37)
  (realized)
  (shape)
  (satisfies yes)
  (maps
    ((0 1 2)
      ((account account) (cost cost) (n n) (ncb ncb) (ncm ncm)
        (item item) (bank-conf bank-conf) (btr btr) (mtr mtr)
        (merc-conf merc-conf) (mtr-0 mtr-0) (btr-0 btr-0) (mtr-1 mtr-1)
        (c c) (m m) (b b))))
  (origs (mtr-1 (4 1)) (btr-0 (3 1)) (ncb (1 0)) (n (1 0)) (ncm (1 0))
    (mtr-0 (2 1)) (btr (0 1))))

(defskeleton minipay
  (vars (account acct) (cost amount) (n ncb ncm data) (item merchandise)
    (bank-conf btr mtr merc-conf mtr-0 btr-0 mtr-1 mtr-2 text)
    (c m b name))
  (defstrand bank 2 (merc-conf-decommit (hash ncm item merc-conf))
    (account account) (cost cost) (n n) (ncb ncb) (bank-conf bank-conf)
    (btr btr) (mtr mtr) (c c) (m m) (b b))
  (defstrand cust 3 (account account) (cost cost) (n n) (ncb ncb)
    (ncm ncm) (item item) (merc-conf merc-conf) (bank-conf bank-conf)
    (btr btr-0) (mtr mtr-1) (c c) (m m) (b b))
  (defstrand merc 2
    (for-bank
      (enc n cost account bank-conf ncb
        (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
    (bank-conf-commit (hash n (hash ncb bank-conf))) (cost cost) (n n)
    (ncm ncm) (item item) (merc-conf merc-conf) (mtr mtr-0) (c c) (m m)
    (b b))
  (defstrand bank 2 (merc-conf-decommit (hash ncm item merc-conf))
    (account account) (cost cost) (n n) (ncb ncb) (bank-conf bank-conf)
    (btr btr-0) (mtr mtr-1) (c c) (m m) (b b))
  (defstrand merc 2
    (for-bank
      (enc n cost account bank-conf ncb
        (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
    (bank-conf-commit (hash n (hash ncb bank-conf))) (cost cost) (n n)
    (ncm ncm) (item item) (merc-conf merc-conf) (mtr mtr-2) (c c) (m m)
    (b b))
  (defstrand merc 4
    (for-bank
      (enc n cost account bank-conf ncb
        (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
    (bank-conf-commit (hash n (hash ncb bank-conf)))
    (bank-conf-decommit (hash ncb bank-conf)) (cost cost) (n n)
    (ncm ncm) (item item) (merc-conf merc-conf) (btr btr-0) (mtr mtr-1)
    (c c) (m m) (b b))
  (precedes ((1 0) (2 0)) ((1 0) (4 0)) ((1 0) (5 0)) ((2 1) (0 0))
    ((3 1) (5 2)) ((4 1) (3 0)) ((5 1) (3 0)) ((5 3) (1 1)))
  (non-orig (privk "enc" m) (privk "sig" c) (privk "sig" m)
    (privk "sig" b))
  (uniq-orig n ncb ncm btr mtr-0 btr-0 mtr-1 mtr-2)
  (facts (neq ncm ncb) (neq n ncm) (neq n ncb))
  (goals
    (forall
      ((account acct) (cost amount) (n ncb ncm data) (item merchandise)
        (bank-conf btr mtr merc-conf mtr-0 btr-0 mtr-1 text)
        (c m b name) (z z-0 z-1 strd))
      (implies
        (and (p "bank" z 2) (p "cust" z-0 3) (p "merc" z-1 2)
          (p "bank" "merc-conf-decommit" z (hash ncm item merc-conf))
          (p "bank" "account" z account) (p "bank" "cost" z cost)
          (p "bank" "n" z n) (p "bank" "ncb" z ncb)
          (p "bank" "bank-conf" z bank-conf) (p "bank" "btr" z btr)
          (p "bank" "mtr" z mtr) (p "bank" "c" z c) (p "bank" "m" z m)
          (p "bank" "b" z b) (p "cust" "account" z-0 account)
          (p "cust" "cost" z-0 cost) (p "cust" "n" z-0 n)
          (p "cust" "ncb" z-0 ncb) (p "cust" "ncm" z-0 ncm)
          (p "cust" "item" z-0 item)
          (p "cust" "merc-conf" z-0 merc-conf)
          (p "cust" "bank-conf" z-0 bank-conf)
          (p "cust" "btr" z-0 btr-0) (p "cust" "mtr" z-0 mtr-1)
          (p "cust" "c" z-0 c) (p "cust" "m" z-0 m) (p "cust" "b" z-0 b)
          (p "merc" "for-bank" z-1
            (enc n cost account bank-conf ncb
              (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
          (p "merc" "bank-conf-commit" z-1
            (hash n (hash ncb bank-conf))) (p "merc" "cost" z-1 cost)
          (p "merc" "n" z-1 n) (p "merc" "ncm" z-1 ncm)
          (p "merc" "item" z-1 item)
          (p "merc" "merc-conf" z-1 merc-conf)
          (p "merc" "mtr" z-1 mtr-0) (p "merc" "c" z-1 c)
          (p "merc" "m" z-1 m) (p "merc" "b" z-1 b) (prec z-0 0 z-1 0)
          (prec z-1 1 z 0) (non (privk "enc" m)) (non (privk "sig" c))
          (non (privk "sig" m)) (non (privk "sig" b)) (uniq-at btr z 1)
          (uniq-at mtr-0 z-1 1) (uniq-at ncm z-0 0) (uniq-at n z-0 0)
          (uniq-at ncb z-0 0) (fact neq n ncb) (fact neq n ncm)
          (fact neq ncm ncb))
        (or
          (and (= mtr-0 mtr) (= btr-0 btr) (= mtr-1 mtr)
            (p "merc" z-1 5) (p "cust" "btr" z-0 btr)
            (p "cust" "mtr" z-0 mtr)
            (p "merc" "bank-conf-decommit" z-1 (hash ncb bank-conf))
            (p "merc" "btr" z-1 btr) (p "merc" "mtr" z-1 mtr)
            (prec z 1 z-1 2) (prec z-1 3 z-0 1) (prec z-1 4 z-0 2)
            (uniq-at mtr z-1 1))
          (exists ((z-2 strd))
            (and (= btr-0 btr) (= mtr-1 mtr) (p "merc" z-2 5)
              (p "cust" "btr" z-0 btr) (p "cust" "mtr" z-0 mtr)
              (p "merc" "for-bank" z-2
                (enc n cost account bank-conf ncb
                  (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
              (p "merc" "bank-conf-commit" z-2
                (hash n (hash ncb bank-conf)))
              (p "merc" "bank-conf-decommit" z-2 (hash ncb bank-conf))
              (p "merc" "cost" z-2 cost) (p "merc" "n" z-2 n)
              (p "merc" "ncm" z-2 ncm) (p "merc" "item" z-2 item)
              (p "merc" "merc-conf" z-2 merc-conf)
              (p "merc" "btr" z-2 btr) (p "merc" "mtr" z-2 mtr)
              (p "merc" "c" z-2 c) (p "merc" "m" z-2 m)
              (p "merc" "b" z-2 b) (prec z 1 z-2 2) (prec z-0 0 z-2 0)
              (prec z-2 1 z 0) (prec z-2 3 z-0 1) (prec z-2 4 z-0 2)
              (uniq-at mtr z-2 1)))
          (exists ((z-2 strd))
            (and (= mtr-1 mtr-0) (p "bank" z-2 2) (p "merc" z-1 5)
              (p "cust" "mtr" z-0 mtr-0)
              (p "bank" "merc-conf-decommit" z-2
                (hash ncm item merc-conf))
              (p "bank" "account" z-2 account)
              (p "bank" "cost" z-2 cost) (p "bank" "n" z-2 n)
              (p "bank" "ncb" z-2 ncb)
              (p "bank" "bank-conf" z-2 bank-conf)
              (p "bank" "btr" z-2 btr-0) (p "bank" "mtr" z-2 mtr-0)
              (p "bank" "c" z-2 c) (p "bank" "m" z-2 m)
              (p "bank" "b" z-2 b)
              (p "merc" "bank-conf-decommit" z-1 (hash ncb bank-conf))
              (p "merc" "btr" z-1 btr-0) (prec z-2 1 z-1 2)
              (prec z-1 1 z-2 0) (prec z-1 3 z-0 1) (prec z-1 4 z-0 2)
              (uniq-at btr-0 z-2 1)))
          (exists ((z-2 z-3 strd))
            (and (p "bank" z-2 2) (p "merc" z-3 5)
              (p "bank" "merc-conf-decommit" z-2
                (hash ncm item merc-conf))
              (p "bank" "account" z-2 account)
              (p "bank" "cost" z-2 cost) (p "bank" "n" z-2 n)
              (p "bank" "ncb" z-2 ncb)
              (p "bank" "bank-conf" z-2 bank-conf)
              (p "bank" "btr" z-2 btr-0) (p "bank" "mtr" z-2 mtr-1)
              (p "bank" "c" z-2 c) (p "bank" "m" z-2 m)
              (p "bank" "b" z-2 b)
              (p "merc" "for-bank" z-3
                (enc n cost account bank-conf ncb
                  (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
              (p "merc" "bank-conf-commit" z-3
                (hash n (hash ncb bank-conf)))
              (p "merc" "bank-conf-decommit" z-3 (hash ncb bank-conf))
              (p "merc" "cost" z-3 cost) (p "merc" "n" z-3 n)
              (p "merc" "ncm" z-3 ncm) (p "merc" "item" z-3 item)
              (p "merc" "merc-conf" z-3 merc-conf)
              (p "merc" "btr" z-3 btr-0) (p "merc" "mtr" z-3 mtr-1)
              (p "merc" "c" z-3 c) (p "merc" "m" z-3 m)
              (p "merc" "b" z-3 b) (prec z-0 0 z-3 0) (prec z-2 1 z-3 2)
              (prec z-3 1 z-2 0) (prec z-3 3 z-0 1) (prec z-3 4 z-0 2)
              (uniq-at mtr-1 z-3 1) (uniq-at btr-0 z-2 1)))))))
  (operation nonce-test
    (contracted
      (for-bank
        (enc n cost account bank-conf ncb
          (hash n (hash ncm item merc-conf)) (pubk "enc" b)))) ncm (5 0)
    (enc n cost item merc-conf ncm (hash n (hash ncb bank-conf))
      (sign
        (order c m b cost
          (enc n cost account bank-conf ncb
            (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
        (privk "sig" c)) (pubk "enc" m)))
  (strand-map 0 1 2 3 4 5)
  (traces
    ((recv
       (enc
         (payreq c m b (hash cost n) (hash ncm item merc-conf) mtr
           (cat
             (sign
               (order c m b cost
                 (enc n cost account bank-conf ncb
                   (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
               (privk "sig" c))
             (enc n cost account bank-conf ncb
               (hash n (hash ncm item merc-conf)) (pubk "enc" b))))
         (pubk "enc" b)))
      (send
        (enc (hash ncb bank-conf)
          (sign
            (bconf
              (hash c m b n cost (hash n (hash ncm item merc-conf))) btr
              mtr) (privk "sig" b)) (pubk "enc" m))))
    ((send
       (enc n cost item merc-conf ncm (hash n (hash ncb bank-conf))
         (sign
           (order c m b cost
             (enc n cost account bank-conf ncb
               (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
           (privk "sig" c)) (pubk "enc" m)))
      (recv
        (sign
          (bconf (hash c m b n cost (hash n (hash ncm item merc-conf)))
            btr-0 mtr-1) (privk "sig" b)))
      (recv
        (sign
          (mconf (hash c m b n item cost (hash n (hash ncb bank-conf)))
            btr-0 mtr-1) (privk "sig" m))))
    ((recv
       (enc n cost item merc-conf ncm (hash n (hash ncb bank-conf))
         (sign
           (order c m b cost
             (enc n cost account bank-conf ncb
               (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
           (privk "sig" c)) (pubk "enc" m)))
      (send
        (enc
          (payreq c m b (hash cost n) (hash ncm item merc-conf) mtr-0
            (cat
              (sign
                (order c m b cost
                  (enc n cost account bank-conf ncb
                    (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
                (privk "sig" c))
              (enc n cost account bank-conf ncb
                (hash n (hash ncm item merc-conf)) (pubk "enc" b))))
          (pubk "enc" b))))
    ((recv
       (enc
         (payreq c m b (hash cost n) (hash ncm item merc-conf) mtr-1
           (cat
             (sign
               (order c m b cost
                 (enc n cost account bank-conf ncb
                   (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
               (privk "sig" c))
             (enc n cost account bank-conf ncb
               (hash n (hash ncm item merc-conf)) (pubk "enc" b))))
         (pubk "enc" b)))
      (send
        (enc (hash ncb bank-conf)
          (sign
            (bconf
              (hash c m b n cost (hash n (hash ncm item merc-conf)))
              btr-0 mtr-1) (privk "sig" b)) (pubk "enc" m))))
    ((recv
       (enc n cost item merc-conf ncm (hash n (hash ncb bank-conf))
         (sign
           (order c m b cost
             (enc n cost account bank-conf ncb
               (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
           (privk "sig" c)) (pubk "enc" m)))
      (send
        (enc
          (payreq c m b (hash cost n) (hash ncm item merc-conf) mtr-2
            (cat
              (sign
                (order c m b cost
                  (enc n cost account bank-conf ncb
                    (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
                (privk "sig" c))
              (enc n cost account bank-conf ncb
                (hash n (hash ncm item merc-conf)) (pubk "enc" b))))
          (pubk "enc" b))))
    ((recv
       (enc n cost item merc-conf ncm (hash n (hash ncb bank-conf))
         (sign
           (order c m b cost
             (enc n cost account bank-conf ncb
               (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
           (privk "sig" c)) (pubk "enc" m)))
      (send
        (enc
          (payreq c m b (hash cost n) (hash ncm item merc-conf) mtr-1
            (cat
              (sign
                (order c m b cost
                  (enc n cost account bank-conf ncb
                    (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
                (privk "sig" c))
              (enc n cost account bank-conf ncb
                (hash n (hash ncm item merc-conf)) (pubk "enc" b))))
          (pubk "enc" b)))
      (recv
        (enc (hash ncb bank-conf)
          (sign
            (bconf
              (hash c m b n cost (hash n (hash ncm item merc-conf)))
              btr-0 mtr-1) (privk "sig" b)) (pubk "enc" m)))
      (send
        (sign
          (bconf (hash c m b n cost (hash n (hash ncm item merc-conf)))
            btr-0 mtr-1) (privk "sig" b)))))
  (label 43)
  (parent 38)
  (unrealized (1 2))
  (maps
    ((0 1 2)
      ((account account) (cost cost) (n n) (ncb ncb) (ncm ncm)
        (item item) (bank-conf bank-conf) (btr btr) (mtr mtr)
        (merc-conf merc-conf) (mtr-0 mtr-0) (btr-0 btr-0) (mtr-1 mtr-1)
        (c c) (m m) (b b))))
  (comment "1 in cohort - 1 not yet seen"))

(defskeleton minipay
  (vars (account acct) (cost amount) (n ncb ncm data) (item merchandise)
    (bank-conf btr mtr mtr-0 btr-0 mtr-1 merc-conf text) (c m b name))
  (defstrand bank 2 (merc-conf-decommit (hash ncm item merc-conf))
    (account account) (cost cost) (n n) (ncb ncb) (bank-conf bank-conf)
    (btr btr) (mtr mtr) (c c) (m m) (b b))
  (defstrand cust 3 (account account) (cost cost) (n n) (ncb ncb)
    (ncm ncm) (item item) (merc-conf merc-conf) (bank-conf bank-conf)
    (btr btr-0) (mtr mtr-1) (c c) (m m) (b b))
  (defstrand merc 2
    (for-bank
      (enc n cost account bank-conf ncb
        (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
    (bank-conf-commit (hash n (hash ncb bank-conf))) (cost cost) (n n)
    (ncm ncm) (item item) (merc-conf merc-conf) (mtr mtr-0) (c c) (m m)
    (b b))
  (defstrand bank 2 (merc-conf-decommit (hash ncm item merc-conf))
    (account account) (cost cost) (n n) (ncb ncb) (bank-conf bank-conf)
    (btr btr-0) (mtr mtr-1) (c c) (m m) (b b))
  (defstrand merc 5
    (for-bank
      (enc n cost account bank-conf ncb
        (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
    (bank-conf-commit (hash n (hash ncb bank-conf)))
    (bank-conf-decommit (hash ncb bank-conf)) (cost cost) (n n)
    (ncm ncm) (item item) (merc-conf merc-conf) (btr btr-0) (mtr mtr-1)
    (c c) (m m) (b b))
  (precedes ((1 0) (2 0)) ((1 0) (4 0)) ((2 1) (0 0)) ((2 1) (3 0))
    ((3 1) (4 2)) ((4 1) (3 0)) ((4 3) (1 1)) ((4 4) (1 2)))
  (non-orig (privk "enc" m) (privk "sig" c) (privk "sig" m)
    (privk "sig" b))
  (uniq-orig n ncb ncm btr mtr-0 btr-0 mtr-1)
  (facts (neq ncm ncb) (neq n ncm) (neq n ncb))
  (goals
    (forall
      ((account acct) (cost amount) (n ncb ncm data) (item merchandise)
        (bank-conf btr mtr merc-conf mtr-0 btr-0 mtr-1 text)
        (c m b name) (z z-0 z-1 strd))
      (implies
        (and (p "bank" z 2) (p "cust" z-0 3) (p "merc" z-1 2)
          (p "bank" "merc-conf-decommit" z (hash ncm item merc-conf))
          (p "bank" "account" z account) (p "bank" "cost" z cost)
          (p "bank" "n" z n) (p "bank" "ncb" z ncb)
          (p "bank" "bank-conf" z bank-conf) (p "bank" "btr" z btr)
          (p "bank" "mtr" z mtr) (p "bank" "c" z c) (p "bank" "m" z m)
          (p "bank" "b" z b) (p "cust" "account" z-0 account)
          (p "cust" "cost" z-0 cost) (p "cust" "n" z-0 n)
          (p "cust" "ncb" z-0 ncb) (p "cust" "ncm" z-0 ncm)
          (p "cust" "item" z-0 item)
          (p "cust" "merc-conf" z-0 merc-conf)
          (p "cust" "bank-conf" z-0 bank-conf)
          (p "cust" "btr" z-0 btr-0) (p "cust" "mtr" z-0 mtr-1)
          (p "cust" "c" z-0 c) (p "cust" "m" z-0 m) (p "cust" "b" z-0 b)
          (p "merc" "for-bank" z-1
            (enc n cost account bank-conf ncb
              (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
          (p "merc" "bank-conf-commit" z-1
            (hash n (hash ncb bank-conf))) (p "merc" "cost" z-1 cost)
          (p "merc" "n" z-1 n) (p "merc" "ncm" z-1 ncm)
          (p "merc" "item" z-1 item)
          (p "merc" "merc-conf" z-1 merc-conf)
          (p "merc" "mtr" z-1 mtr-0) (p "merc" "c" z-1 c)
          (p "merc" "m" z-1 m) (p "merc" "b" z-1 b) (prec z-0 0 z-1 0)
          (prec z-1 1 z 0) (non (privk "enc" m)) (non (privk "sig" c))
          (non (privk "sig" m)) (non (privk "sig" b)) (uniq-at btr z 1)
          (uniq-at mtr-0 z-1 1) (uniq-at ncm z-0 0) (uniq-at n z-0 0)
          (uniq-at ncb z-0 0) (fact neq n ncb) (fact neq n ncm)
          (fact neq ncm ncb))
        (or
          (and (= mtr-0 mtr) (= btr-0 btr) (= mtr-1 mtr)
            (p "merc" z-1 5) (p "cust" "btr" z-0 btr)
            (p "cust" "mtr" z-0 mtr)
            (p "merc" "bank-conf-decommit" z-1 (hash ncb bank-conf))
            (p "merc" "btr" z-1 btr) (p "merc" "mtr" z-1 mtr)
            (prec z 1 z-1 2) (prec z-1 3 z-0 1) (prec z-1 4 z-0 2)
            (uniq-at mtr z-1 1))
          (exists ((z-2 strd))
            (and (= btr-0 btr) (= mtr-1 mtr) (p "merc" z-2 5)
              (p "cust" "btr" z-0 btr) (p "cust" "mtr" z-0 mtr)
              (p "merc" "for-bank" z-2
                (enc n cost account bank-conf ncb
                  (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
              (p "merc" "bank-conf-commit" z-2
                (hash n (hash ncb bank-conf)))
              (p "merc" "bank-conf-decommit" z-2 (hash ncb bank-conf))
              (p "merc" "cost" z-2 cost) (p "merc" "n" z-2 n)
              (p "merc" "ncm" z-2 ncm) (p "merc" "item" z-2 item)
              (p "merc" "merc-conf" z-2 merc-conf)
              (p "merc" "btr" z-2 btr) (p "merc" "mtr" z-2 mtr)
              (p "merc" "c" z-2 c) (p "merc" "m" z-2 m)
              (p "merc" "b" z-2 b) (prec z 1 z-2 2) (prec z-0 0 z-2 0)
              (prec z-2 1 z 0) (prec z-2 3 z-0 1) (prec z-2 4 z-0 2)
              (uniq-at mtr z-2 1)))
          (exists ((z-2 strd))
            (and (= mtr-1 mtr-0) (p "bank" z-2 2) (p "merc" z-1 5)
              (p "cust" "mtr" z-0 mtr-0)
              (p "bank" "merc-conf-decommit" z-2
                (hash ncm item merc-conf))
              (p "bank" "account" z-2 account)
              (p "bank" "cost" z-2 cost) (p "bank" "n" z-2 n)
              (p "bank" "ncb" z-2 ncb)
              (p "bank" "bank-conf" z-2 bank-conf)
              (p "bank" "btr" z-2 btr-0) (p "bank" "mtr" z-2 mtr-0)
              (p "bank" "c" z-2 c) (p "bank" "m" z-2 m)
              (p "bank" "b" z-2 b)
              (p "merc" "bank-conf-decommit" z-1 (hash ncb bank-conf))
              (p "merc" "btr" z-1 btr-0) (prec z-2 1 z-1 2)
              (prec z-1 1 z-2 0) (prec z-1 3 z-0 1) (prec z-1 4 z-0 2)
              (uniq-at btr-0 z-2 1)))
          (exists ((z-2 z-3 strd))
            (and (p "bank" z-2 2) (p "merc" z-3 5)
              (p "bank" "merc-conf-decommit" z-2
                (hash ncm item merc-conf))
              (p "bank" "account" z-2 account)
              (p "bank" "cost" z-2 cost) (p "bank" "n" z-2 n)
              (p "bank" "ncb" z-2 ncb)
              (p "bank" "bank-conf" z-2 bank-conf)
              (p "bank" "btr" z-2 btr-0) (p "bank" "mtr" z-2 mtr-1)
              (p "bank" "c" z-2 c) (p "bank" "m" z-2 m)
              (p "bank" "b" z-2 b)
              (p "merc" "for-bank" z-3
                (enc n cost account bank-conf ncb
                  (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
              (p "merc" "bank-conf-commit" z-3
                (hash n (hash ncb bank-conf)))
              (p "merc" "bank-conf-decommit" z-3 (hash ncb bank-conf))
              (p "merc" "cost" z-3 cost) (p "merc" "n" z-3 n)
              (p "merc" "ncm" z-3 ncm) (p "merc" "item" z-3 item)
              (p "merc" "merc-conf" z-3 merc-conf)
              (p "merc" "btr" z-3 btr-0) (p "merc" "mtr" z-3 mtr-1)
              (p "merc" "c" z-3 c) (p "merc" "m" z-3 m)
              (p "merc" "b" z-3 b) (prec z-0 0 z-3 0) (prec z-2 1 z-3 2)
              (prec z-3 1 z-2 0) (prec z-3 3 z-0 1) (prec z-3 4 z-0 2)
              (uniq-at mtr-1 z-3 1) (uniq-at btr-0 z-2 1)))))))
  (operation encryption-test (displaced 4 5 merc 5)
    (sign
      (mconf (hash c m b n item cost (hash n (hash ncb bank-conf)))
        btr-0 mtr-1) (privk "sig" m)) (1 2))
  (strand-map 0 1 2 3 4)
  (traces
    ((recv
       (enc
         (payreq c m b (hash cost n) (hash ncm item merc-conf) mtr
           (cat
             (sign
               (order c m b cost
                 (enc n cost account bank-conf ncb
                   (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
               (privk "sig" c))
             (enc n cost account bank-conf ncb
               (hash n (hash ncm item merc-conf)) (pubk "enc" b))))
         (pubk "enc" b)))
      (send
        (enc (hash ncb bank-conf)
          (sign
            (bconf
              (hash c m b n cost (hash n (hash ncm item merc-conf))) btr
              mtr) (privk "sig" b)) (pubk "enc" m))))
    ((send
       (enc n cost item merc-conf ncm (hash n (hash ncb bank-conf))
         (sign
           (order c m b cost
             (enc n cost account bank-conf ncb
               (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
           (privk "sig" c)) (pubk "enc" m)))
      (recv
        (sign
          (bconf (hash c m b n cost (hash n (hash ncm item merc-conf)))
            btr-0 mtr-1) (privk "sig" b)))
      (recv
        (sign
          (mconf (hash c m b n item cost (hash n (hash ncb bank-conf)))
            btr-0 mtr-1) (privk "sig" m))))
    ((recv
       (enc n cost item merc-conf ncm (hash n (hash ncb bank-conf))
         (sign
           (order c m b cost
             (enc n cost account bank-conf ncb
               (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
           (privk "sig" c)) (pubk "enc" m)))
      (send
        (enc
          (payreq c m b (hash cost n) (hash ncm item merc-conf) mtr-0
            (cat
              (sign
                (order c m b cost
                  (enc n cost account bank-conf ncb
                    (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
                (privk "sig" c))
              (enc n cost account bank-conf ncb
                (hash n (hash ncm item merc-conf)) (pubk "enc" b))))
          (pubk "enc" b))))
    ((recv
       (enc
         (payreq c m b (hash cost n) (hash ncm item merc-conf) mtr-1
           (cat
             (sign
               (order c m b cost
                 (enc n cost account bank-conf ncb
                   (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
               (privk "sig" c))
             (enc n cost account bank-conf ncb
               (hash n (hash ncm item merc-conf)) (pubk "enc" b))))
         (pubk "enc" b)))
      (send
        (enc (hash ncb bank-conf)
          (sign
            (bconf
              (hash c m b n cost (hash n (hash ncm item merc-conf)))
              btr-0 mtr-1) (privk "sig" b)) (pubk "enc" m))))
    ((recv
       (enc n cost item merc-conf ncm (hash n (hash ncb bank-conf))
         (sign
           (order c m b cost
             (enc n cost account bank-conf ncb
               (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
           (privk "sig" c)) (pubk "enc" m)))
      (send
        (enc
          (payreq c m b (hash cost n) (hash ncm item merc-conf) mtr-1
            (cat
              (sign
                (order c m b cost
                  (enc n cost account bank-conf ncb
                    (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
                (privk "sig" c))
              (enc n cost account bank-conf ncb
                (hash n (hash ncm item merc-conf)) (pubk "enc" b))))
          (pubk "enc" b)))
      (recv
        (enc (hash ncb bank-conf)
          (sign
            (bconf
              (hash c m b n cost (hash n (hash ncm item merc-conf)))
              btr-0 mtr-1) (privk "sig" b)) (pubk "enc" m)))
      (send
        (sign
          (bconf (hash c m b n cost (hash n (hash ncm item merc-conf)))
            btr-0 mtr-1) (privk "sig" b)))
      (send
        (sign
          (mconf (hash c m b n item cost (hash n (hash ncb bank-conf)))
            btr-0 mtr-1) (privk "sig" m)))))
  (label 44)
  (parent 40)
  (realized)
  (seen 42)
  (seen-ops (42 (homomorphism-check 0 1 2 3 4)))
  (satisfies yes)
  (maps
    ((0 1 2)
      ((account account) (cost cost) (n n) (ncb ncb) (ncm ncm)
        (item item) (bank-conf bank-conf) (btr btr) (mtr mtr)
        (merc-conf merc-conf) (mtr-0 mtr-0) (btr-0 btr-0) (mtr-1 mtr-1)
        (c c) (m m) (b b))))
  (origs (mtr-1 (4 1)) (mtr-0 (2 1)) (btr-0 (3 1)) (ncb (1 0)) (n (1 0))
    (ncm (1 0)) (btr (0 1))))

(defskeleton minipay
  (vars (account acct) (cost amount) (n ncb ncm data) (item merchandise)
    (bank-conf btr mtr mtr-0 btr-0 mtr-1 mtr-2 merc-conf text)
    (c m b name))
  (defstrand bank 2 (merc-conf-decommit (hash ncm item merc-conf))
    (account account) (cost cost) (n n) (ncb ncb) (bank-conf bank-conf)
    (btr btr) (mtr mtr) (c c) (m m) (b b))
  (defstrand cust 3 (account account) (cost cost) (n n) (ncb ncb)
    (ncm ncm) (item item) (merc-conf merc-conf) (bank-conf bank-conf)
    (btr btr-0) (mtr mtr-1) (c c) (m m) (b b))
  (defstrand merc 2
    (for-bank
      (enc n cost account bank-conf ncb
        (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
    (bank-conf-commit (hash n (hash ncb bank-conf))) (cost cost) (n n)
    (ncm ncm) (item item) (merc-conf merc-conf) (mtr mtr-0) (c c) (m m)
    (b b))
  (defstrand bank 2 (merc-conf-decommit (hash ncm item merc-conf))
    (account account) (cost cost) (n n) (ncb ncb) (bank-conf bank-conf)
    (btr btr-0) (mtr mtr-1) (c c) (m m) (b b))
  (defstrand merc 2
    (for-bank
      (enc n cost account bank-conf ncb
        (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
    (bank-conf-commit (hash n (hash ncb bank-conf))) (cost cost) (n n)
    (ncm ncm) (item item) (merc-conf merc-conf) (mtr mtr-2) (c c) (m m)
    (b b))
  (defstrand merc 5
    (for-bank
      (enc n cost account bank-conf ncb
        (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
    (bank-conf-commit (hash n (hash ncb bank-conf)))
    (bank-conf-decommit (hash ncb bank-conf)) (cost cost) (n n)
    (ncm ncm) (item item) (merc-conf merc-conf) (btr btr-0) (mtr mtr-1)
    (c c) (m m) (b b))
  (precedes ((1 0) (2 0)) ((1 0) (4 0)) ((1 0) (5 0)) ((2 1) (0 0))
    ((3 1) (5 2)) ((4 1) (3 0)) ((5 1) (3 0)) ((5 3) (1 1))
    ((5 4) (1 2)))
  (non-orig (privk "enc" m) (privk "sig" c) (privk "sig" m)
    (privk "sig" b))
  (uniq-orig n ncb ncm btr mtr-0 btr-0 mtr-1 mtr-2)
  (facts (neq ncm ncb) (neq n ncm) (neq n ncb))
  (goals
    (forall
      ((account acct) (cost amount) (n ncb ncm data) (item merchandise)
        (bank-conf btr mtr merc-conf mtr-0 btr-0 mtr-1 text)
        (c m b name) (z z-0 z-1 strd))
      (implies
        (and (p "bank" z 2) (p "cust" z-0 3) (p "merc" z-1 2)
          (p "bank" "merc-conf-decommit" z (hash ncm item merc-conf))
          (p "bank" "account" z account) (p "bank" "cost" z cost)
          (p "bank" "n" z n) (p "bank" "ncb" z ncb)
          (p "bank" "bank-conf" z bank-conf) (p "bank" "btr" z btr)
          (p "bank" "mtr" z mtr) (p "bank" "c" z c) (p "bank" "m" z m)
          (p "bank" "b" z b) (p "cust" "account" z-0 account)
          (p "cust" "cost" z-0 cost) (p "cust" "n" z-0 n)
          (p "cust" "ncb" z-0 ncb) (p "cust" "ncm" z-0 ncm)
          (p "cust" "item" z-0 item)
          (p "cust" "merc-conf" z-0 merc-conf)
          (p "cust" "bank-conf" z-0 bank-conf)
          (p "cust" "btr" z-0 btr-0) (p "cust" "mtr" z-0 mtr-1)
          (p "cust" "c" z-0 c) (p "cust" "m" z-0 m) (p "cust" "b" z-0 b)
          (p "merc" "for-bank" z-1
            (enc n cost account bank-conf ncb
              (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
          (p "merc" "bank-conf-commit" z-1
            (hash n (hash ncb bank-conf))) (p "merc" "cost" z-1 cost)
          (p "merc" "n" z-1 n) (p "merc" "ncm" z-1 ncm)
          (p "merc" "item" z-1 item)
          (p "merc" "merc-conf" z-1 merc-conf)
          (p "merc" "mtr" z-1 mtr-0) (p "merc" "c" z-1 c)
          (p "merc" "m" z-1 m) (p "merc" "b" z-1 b) (prec z-0 0 z-1 0)
          (prec z-1 1 z 0) (non (privk "enc" m)) (non (privk "sig" c))
          (non (privk "sig" m)) (non (privk "sig" b)) (uniq-at btr z 1)
          (uniq-at mtr-0 z-1 1) (uniq-at ncm z-0 0) (uniq-at n z-0 0)
          (uniq-at ncb z-0 0) (fact neq n ncb) (fact neq n ncm)
          (fact neq ncm ncb))
        (or
          (and (= mtr-0 mtr) (= btr-0 btr) (= mtr-1 mtr)
            (p "merc" z-1 5) (p "cust" "btr" z-0 btr)
            (p "cust" "mtr" z-0 mtr)
            (p "merc" "bank-conf-decommit" z-1 (hash ncb bank-conf))
            (p "merc" "btr" z-1 btr) (p "merc" "mtr" z-1 mtr)
            (prec z 1 z-1 2) (prec z-1 3 z-0 1) (prec z-1 4 z-0 2)
            (uniq-at mtr z-1 1))
          (exists ((z-2 strd))
            (and (= btr-0 btr) (= mtr-1 mtr) (p "merc" z-2 5)
              (p "cust" "btr" z-0 btr) (p "cust" "mtr" z-0 mtr)
              (p "merc" "for-bank" z-2
                (enc n cost account bank-conf ncb
                  (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
              (p "merc" "bank-conf-commit" z-2
                (hash n (hash ncb bank-conf)))
              (p "merc" "bank-conf-decommit" z-2 (hash ncb bank-conf))
              (p "merc" "cost" z-2 cost) (p "merc" "n" z-2 n)
              (p "merc" "ncm" z-2 ncm) (p "merc" "item" z-2 item)
              (p "merc" "merc-conf" z-2 merc-conf)
              (p "merc" "btr" z-2 btr) (p "merc" "mtr" z-2 mtr)
              (p "merc" "c" z-2 c) (p "merc" "m" z-2 m)
              (p "merc" "b" z-2 b) (prec z 1 z-2 2) (prec z-0 0 z-2 0)
              (prec z-2 1 z 0) (prec z-2 3 z-0 1) (prec z-2 4 z-0 2)
              (uniq-at mtr z-2 1)))
          (exists ((z-2 strd))
            (and (= mtr-1 mtr-0) (p "bank" z-2 2) (p "merc" z-1 5)
              (p "cust" "mtr" z-0 mtr-0)
              (p "bank" "merc-conf-decommit" z-2
                (hash ncm item merc-conf))
              (p "bank" "account" z-2 account)
              (p "bank" "cost" z-2 cost) (p "bank" "n" z-2 n)
              (p "bank" "ncb" z-2 ncb)
              (p "bank" "bank-conf" z-2 bank-conf)
              (p "bank" "btr" z-2 btr-0) (p "bank" "mtr" z-2 mtr-0)
              (p "bank" "c" z-2 c) (p "bank" "m" z-2 m)
              (p "bank" "b" z-2 b)
              (p "merc" "bank-conf-decommit" z-1 (hash ncb bank-conf))
              (p "merc" "btr" z-1 btr-0) (prec z-2 1 z-1 2)
              (prec z-1 1 z-2 0) (prec z-1 3 z-0 1) (prec z-1 4 z-0 2)
              (uniq-at btr-0 z-2 1)))
          (exists ((z-2 z-3 strd))
            (and (p "bank" z-2 2) (p "merc" z-3 5)
              (p "bank" "merc-conf-decommit" z-2
                (hash ncm item merc-conf))
              (p "bank" "account" z-2 account)
              (p "bank" "cost" z-2 cost) (p "bank" "n" z-2 n)
              (p "bank" "ncb" z-2 ncb)
              (p "bank" "bank-conf" z-2 bank-conf)
              (p "bank" "btr" z-2 btr-0) (p "bank" "mtr" z-2 mtr-1)
              (p "bank" "c" z-2 c) (p "bank" "m" z-2 m)
              (p "bank" "b" z-2 b)
              (p "merc" "for-bank" z-3
                (enc n cost account bank-conf ncb
                  (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
              (p "merc" "bank-conf-commit" z-3
                (hash n (hash ncb bank-conf)))
              (p "merc" "bank-conf-decommit" z-3 (hash ncb bank-conf))
              (p "merc" "cost" z-3 cost) (p "merc" "n" z-3 n)
              (p "merc" "ncm" z-3 ncm) (p "merc" "item" z-3 item)
              (p "merc" "merc-conf" z-3 merc-conf)
              (p "merc" "btr" z-3 btr-0) (p "merc" "mtr" z-3 mtr-1)
              (p "merc" "c" z-3 c) (p "merc" "m" z-3 m)
              (p "merc" "b" z-3 b) (prec z-0 0 z-3 0) (prec z-2 1 z-3 2)
              (prec z-3 1 z-2 0) (prec z-3 3 z-0 1) (prec z-3 4 z-0 2)
              (uniq-at mtr-1 z-3 1) (uniq-at btr-0 z-2 1)))))))
  (operation encryption-test (displaced 5 6 merc 5)
    (sign
      (mconf (hash c m b n item cost (hash n (hash ncb bank-conf)))
        btr-0 mtr-1) (privk "sig" m)) (1 2))
  (strand-map 0 1 2 3 4 5)
  (traces
    ((recv
       (enc
         (payreq c m b (hash cost n) (hash ncm item merc-conf) mtr
           (cat
             (sign
               (order c m b cost
                 (enc n cost account bank-conf ncb
                   (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
               (privk "sig" c))
             (enc n cost account bank-conf ncb
               (hash n (hash ncm item merc-conf)) (pubk "enc" b))))
         (pubk "enc" b)))
      (send
        (enc (hash ncb bank-conf)
          (sign
            (bconf
              (hash c m b n cost (hash n (hash ncm item merc-conf))) btr
              mtr) (privk "sig" b)) (pubk "enc" m))))
    ((send
       (enc n cost item merc-conf ncm (hash n (hash ncb bank-conf))
         (sign
           (order c m b cost
             (enc n cost account bank-conf ncb
               (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
           (privk "sig" c)) (pubk "enc" m)))
      (recv
        (sign
          (bconf (hash c m b n cost (hash n (hash ncm item merc-conf)))
            btr-0 mtr-1) (privk "sig" b)))
      (recv
        (sign
          (mconf (hash c m b n item cost (hash n (hash ncb bank-conf)))
            btr-0 mtr-1) (privk "sig" m))))
    ((recv
       (enc n cost item merc-conf ncm (hash n (hash ncb bank-conf))
         (sign
           (order c m b cost
             (enc n cost account bank-conf ncb
               (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
           (privk "sig" c)) (pubk "enc" m)))
      (send
        (enc
          (payreq c m b (hash cost n) (hash ncm item merc-conf) mtr-0
            (cat
              (sign
                (order c m b cost
                  (enc n cost account bank-conf ncb
                    (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
                (privk "sig" c))
              (enc n cost account bank-conf ncb
                (hash n (hash ncm item merc-conf)) (pubk "enc" b))))
          (pubk "enc" b))))
    ((recv
       (enc
         (payreq c m b (hash cost n) (hash ncm item merc-conf) mtr-1
           (cat
             (sign
               (order c m b cost
                 (enc n cost account bank-conf ncb
                   (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
               (privk "sig" c))
             (enc n cost account bank-conf ncb
               (hash n (hash ncm item merc-conf)) (pubk "enc" b))))
         (pubk "enc" b)))
      (send
        (enc (hash ncb bank-conf)
          (sign
            (bconf
              (hash c m b n cost (hash n (hash ncm item merc-conf)))
              btr-0 mtr-1) (privk "sig" b)) (pubk "enc" m))))
    ((recv
       (enc n cost item merc-conf ncm (hash n (hash ncb bank-conf))
         (sign
           (order c m b cost
             (enc n cost account bank-conf ncb
               (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
           (privk "sig" c)) (pubk "enc" m)))
      (send
        (enc
          (payreq c m b (hash cost n) (hash ncm item merc-conf) mtr-2
            (cat
              (sign
                (order c m b cost
                  (enc n cost account bank-conf ncb
                    (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
                (privk "sig" c))
              (enc n cost account bank-conf ncb
                (hash n (hash ncm item merc-conf)) (pubk "enc" b))))
          (pubk "enc" b))))
    ((recv
       (enc n cost item merc-conf ncm (hash n (hash ncb bank-conf))
         (sign
           (order c m b cost
             (enc n cost account bank-conf ncb
               (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
           (privk "sig" c)) (pubk "enc" m)))
      (send
        (enc
          (payreq c m b (hash cost n) (hash ncm item merc-conf) mtr-1
            (cat
              (sign
                (order c m b cost
                  (enc n cost account bank-conf ncb
                    (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
                (privk "sig" c))
              (enc n cost account bank-conf ncb
                (hash n (hash ncm item merc-conf)) (pubk "enc" b))))
          (pubk "enc" b)))
      (recv
        (enc (hash ncb bank-conf)
          (sign
            (bconf
              (hash c m b n cost (hash n (hash ncm item merc-conf)))
              btr-0 mtr-1) (privk "sig" b)) (pubk "enc" m)))
      (send
        (sign
          (bconf (hash c m b n cost (hash n (hash ncm item merc-conf)))
            btr-0 mtr-1) (privk "sig" b)))
      (send
        (sign
          (mconf (hash c m b n item cost (hash n (hash ncb bank-conf)))
            btr-0 mtr-1) (privk "sig" m)))))
  (label 45)
  (parent 43)
  (realized)
  (seen 42)
  (seen-ops (42 (homomorphism-check 0 1 2 3 5)))
  (satisfies yes)
  (maps
    ((0 1 2)
      ((account account) (cost cost) (n n) (ncb ncb) (ncm ncm)
        (item item) (bank-conf bank-conf) (btr btr) (mtr mtr)
        (merc-conf merc-conf) (mtr-0 mtr-0) (btr-0 btr-0) (mtr-1 mtr-1)
        (c c) (m m) (b b))))
  (origs (mtr-1 (5 1)) (mtr-2 (4 1)) (btr-0 (3 1)) (ncb (1 0)) (n (1 0))
    (ncm (1 0)) (mtr-0 (2 1)) (btr (0 1))))

(comment "Nothing left to do")

(defprotocol minipay basic
  (defrole cust
    (vars (c m b name) (cost amount) (item merchandise)
      (merc-conf bank-conf btr mtr text) (account acct)
      (n ncb ncm data))
    (trace
      (send
        (enc n cost item merc-conf ncm (hash n (hash ncb bank-conf))
          (sign
            (order c m b cost
              (enc n cost account bank-conf ncb
                (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
            (privk "sig" c)) (pubk "enc" m)))
      (recv
        (sign
          (bconf (hash c m b n cost (hash n (hash ncm item merc-conf)))
            btr mtr) (privk "sig" b)))
      (recv
        (sign
          (mconf (hash c m b n item cost (hash n (hash ncb bank-conf)))
            btr mtr) (privk "sig" m))))
    (facts (neq n ncb) (neq n ncm) (neq ncm ncb)))
  (defrole merc
    (vars (c m b name) (cost amount) (item merchandise)
      (merc-conf btr mtr text) (n ncm data)
      (for-bank bank-conf-commit bank-conf-decommit mesg))
    (trace
      (recv
        (enc n cost item merc-conf ncm bank-conf-commit
          (sign (order c m b cost for-bank) (privk "sig" c))
          (pubk "enc" m)))
      (send
        (enc
          (payreq c m b (hash cost n) (hash ncm item merc-conf) mtr
            (cat (sign (order c m b cost for-bank) (privk "sig" c))
              for-bank)) (pubk "enc" b)))
      (recv
        (enc bank-conf-decommit
          (sign
            (bconf
              (hash c m b n cost (hash n (hash ncm item merc-conf))) btr
              mtr) (privk "sig" b)) (pubk "enc" m)))
      (send
        (sign
          (bconf (hash c m b n cost (hash n (hash ncm item merc-conf)))
            btr mtr) (privk "sig" b)))
      (send
        (sign
          (mconf (hash c m b n item cost (hash n bank-conf-decommit))
            btr mtr) (privk "sig" m))))
    (uniq-orig mtr))
  (defrole bank
    (vars (c m b name) (cost amount) (bank-conf btr mtr text)
      (merc-conf-decommit mesg) (account acct) (n ncb data))
    (trace
      (recv
        (enc
          (payreq c m b (hash cost n) merc-conf-decommit mtr
            (cat
              (sign
                (order c m b cost
                  (enc n cost account bank-conf ncb
                    (hash n merc-conf-decommit) (pubk "enc" b)))
                (privk "sig" c))
              (enc n cost account bank-conf ncb
                (hash n merc-conf-decommit) (pubk "enc" b))))
          (pubk "enc" b)))
      (send
        (enc (hash ncb bank-conf)
          (sign
            (bconf (hash c m b n cost (hash n merc-conf-decommit)) btr
              mtr) (privk "sig" b)) (pubk "enc" m))))
    (uniq-orig btr))
  (defrule cheq-merc-4
    (forall
      ((z strd) (n data) (bank-conf-decommit bank-conf-commit mesg))
      (implies
        (and (p "merc" z (idx 4)) (p "merc" "n" z n)
          (p "merc" "bank-conf-decommit" z bank-conf-decommit)
          (p "merc" "bank-conf-commit" z bank-conf-commit))
        (= bank-conf-commit (hash n bank-conf-decommit)))))
  (defgenrule neqRl_indx
    (forall ((x indx)) (implies (fact neq x x) (false))))
  (defgenrule neqRl_strd
    (forall ((x strd)) (implies (fact neq x x) (false))))
  (defgenrule neqRl_mesg
    (forall ((x mesg)) (implies (fact neq x x) (false))))
  (defgenrule fact-cust-neq2
    (forall ((z strd) (ncb n data))
      (implies
        (and (p "cust" z (idx 1)) (p "cust" "n" z n)
          (p "cust" "ncb" z ncb)) (fact neq n ncb))))
  (defgenrule fact-cust-neq1
    (forall ((z strd) (ncm n data))
      (implies
        (and (p "cust" z (idx 1)) (p "cust" "n" z n)
          (p "cust" "ncm" z ncm)) (fact neq n ncm))))
  (defgenrule fact-cust-neq0
    (forall ((z strd) (ncb ncm data))
      (implies
        (and (p "cust" z (idx 1)) (p "cust" "ncm" z ncm)
          (p "cust" "ncb" z ncb)) (fact neq ncm ncb))))
  (defgenrule neqRl_indx
    (forall ((x indx)) (implies (fact neq x x) (false))))
  (defgenrule neqRl_strd
    (forall ((x strd)) (implies (fact neq x x) (false))))
  (defgenrule neqRl_mesg
    (forall ((x mesg)) (implies (fact neq x x) (false))))
  (defgenrule fact-cust-neq2
    (forall ((z strd) (ncb n data))
      (implies
        (and (p "cust" z (idx 1)) (p "cust" "n" z n)
          (p "cust" "ncb" z ncb)) (fact neq n ncb))))
  (defgenrule fact-cust-neq1
    (forall ((z strd) (ncm n data))
      (implies
        (and (p "cust" z (idx 1)) (p "cust" "n" z n)
          (p "cust" "ncm" z ncm)) (fact neq n ncm))))
  (defgenrule fact-cust-neq0
    (forall ((z strd) (ncb ncm data))
      (implies
        (and (p "cust" z (idx 1)) (p "cust" "ncm" z ncm)
          (p "cust" "ncb" z ncb)) (fact neq ncm ncb))))
  (lang (acct atom) (amount atom) (merchandise atom) (sign sign)
    (order (tuple 5)) (bconf (tuple 3)) (mconf (tuple 3))
    (payreq (tuple 7))))

(defskeleton minipay
  (vars (for-bank bank-conf-commit bank-conf-decommit mesg)
    (cost amount) (n ncm data) (item merchandise)
    (merc-conf btr mtr text) (c m b name))
  (defstrand merc 4 (for-bank for-bank)
    (bank-conf-commit bank-conf-commit)
    (bank-conf-decommit bank-conf-decommit) (cost cost) (n n) (ncm ncm)
    (item item) (merc-conf merc-conf) (btr btr) (mtr mtr) (c c) (m m)
    (b b))
  (non-orig (privk "enc" m) (privk "enc" b) (privk "sig" m)
    (privk "sig" b))
  (uniq-orig mtr)
  (goals
    (forall
      ((for-bank bank-conf-commit bank-conf-decommit mesg) (cost amount)
        (n ncm data) (item merchandise) (merc-conf btr mtr text)
        (c m b name) (z strd))
      (implies
        (and (p "merc" z 4) (p "merc" "for-bank" z for-bank)
          (p "merc" "bank-conf-commit" z bank-conf-commit)
          (p "merc" "bank-conf-decommit" z bank-conf-decommit)
          (p "merc" "cost" z cost) (p "merc" "n" z n)
          (p "merc" "ncm" z ncm) (p "merc" "item" z item)
          (p "merc" "merc-conf" z merc-conf) (p "merc" "btr" z btr)
          (p "merc" "mtr" z mtr) (p "merc" "c" z c) (p "merc" "m" z m)
          (p "merc" "b" z b) (non (privk "enc" m)) (non (privk "enc" b))
          (non (privk "sig" m)) (non (privk "sig" b)) (uniq-at mtr z 1))
        (exists ((account acct) (ncb data) (bank-conf text) (z-0 strd))
          (and
            (= for-bank
              (enc n cost account bank-conf ncb
                (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
            (= bank-conf-commit (hash n (hash ncb bank-conf)))
            (= bank-conf-decommit (hash ncb bank-conf)) (p "bank" z-0 2)
            (p "merc" "for-bank" z
              (enc n cost account bank-conf ncb
                (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
            (p "merc" "bank-conf-commit" z
              (hash n (hash ncb bank-conf)))
            (p "merc" "bank-conf-decommit" z (hash ncb bank-conf))
            (p "bank" "merc-conf-decommit" z-0
              (hash ncm item merc-conf))
            (p "bank" "account" z-0 account) (p "bank" "cost" z-0 cost)
            (p "bank" "n" z-0 n) (p "bank" "ncb" z-0 ncb)
            (p "bank" "bank-conf" z-0 bank-conf)
            (p "bank" "btr" z-0 btr) (p "bank" "mtr" z-0 mtr)
            (p "bank" "c" z-0 c) (p "bank" "m" z-0 m)
            (p "bank" "b" z-0 b) (prec z 1 z-0 0) (prec z-0 1 z 2)
            (uniq-at btr z-0 1))))))
  (traces
    ((recv
       (enc n cost item merc-conf ncm bank-conf-commit
         (sign (order c m b cost for-bank) (privk "sig" c))
         (pubk "enc" m)))
      (send
        (enc
          (payreq c m b (hash cost n) (hash ncm item merc-conf) mtr
            (cat (sign (order c m b cost for-bank) (privk "sig" c))
              for-bank)) (pubk "enc" b)))
      (recv
        (enc bank-conf-decommit
          (sign
            (bconf
              (hash c m b n cost (hash n (hash ncm item merc-conf))) btr
              mtr) (privk "sig" b)) (pubk "enc" m)))
      (send
        (sign
          (bconf (hash c m b n cost (hash n (hash ncm item merc-conf)))
            btr mtr) (privk "sig" b)))))
  (label 46)
  (unrealized (0 2))
  (maps
    ((0)
      ((for-bank for-bank) (bank-conf-commit bank-conf-commit)
        (bank-conf-decommit bank-conf-decommit) (cost cost) (n n)
        (ncm ncm) (item item) (merc-conf merc-conf) (btr btr) (mtr mtr)
        (c c) (m m) (b b))))
  (origs (mtr (0 1)))
  (comment "Not closed under rules"))

(defskeleton minipay
  (vars (for-bank bank-conf-decommit mesg) (cost amount) (n ncm data)
    (item merchandise) (merc-conf btr mtr text) (c m b name))
  (defstrand merc 4 (for-bank for-bank)
    (bank-conf-commit (hash n bank-conf-decommit))
    (bank-conf-decommit bank-conf-decommit) (cost cost) (n n) (ncm ncm)
    (item item) (merc-conf merc-conf) (btr btr) (mtr mtr) (c c) (m m)
    (b b))
  (non-orig (privk "enc" m) (privk "enc" b) (privk "sig" m)
    (privk "sig" b))
  (uniq-orig mtr)
  (goals
    (forall
      ((for-bank bank-conf-commit bank-conf-decommit mesg) (cost amount)
        (n ncm data) (item merchandise) (merc-conf btr mtr text)
        (c m b name) (z strd))
      (implies
        (and (p "merc" z 4) (p "merc" "for-bank" z for-bank)
          (p "merc" "bank-conf-commit" z bank-conf-commit)
          (p "merc" "bank-conf-decommit" z bank-conf-decommit)
          (p "merc" "cost" z cost) (p "merc" "n" z n)
          (p "merc" "ncm" z ncm) (p "merc" "item" z item)
          (p "merc" "merc-conf" z merc-conf) (p "merc" "btr" z btr)
          (p "merc" "mtr" z mtr) (p "merc" "c" z c) (p "merc" "m" z m)
          (p "merc" "b" z b) (non (privk "enc" m)) (non (privk "enc" b))
          (non (privk "sig" m)) (non (privk "sig" b)) (uniq-at mtr z 1))
        (exists ((account acct) (ncb data) (bank-conf text) (z-0 strd))
          (and
            (= for-bank
              (enc n cost account bank-conf ncb
                (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
            (= bank-conf-commit (hash n (hash ncb bank-conf)))
            (= bank-conf-decommit (hash ncb bank-conf)) (p "bank" z-0 2)
            (p "merc" "for-bank" z
              (enc n cost account bank-conf ncb
                (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
            (p "merc" "bank-conf-commit" z
              (hash n (hash ncb bank-conf)))
            (p "merc" "bank-conf-decommit" z (hash ncb bank-conf))
            (p "bank" "merc-conf-decommit" z-0
              (hash ncm item merc-conf))
            (p "bank" "account" z-0 account) (p "bank" "cost" z-0 cost)
            (p "bank" "n" z-0 n) (p "bank" "ncb" z-0 ncb)
            (p "bank" "bank-conf" z-0 bank-conf)
            (p "bank" "btr" z-0 btr) (p "bank" "mtr" z-0 mtr)
            (p "bank" "c" z-0 c) (p "bank" "m" z-0 m)
            (p "bank" "b" z-0 b) (prec z 1 z-0 0) (prec z-0 1 z 2)
            (uniq-at btr z-0 1))))))
  (rule cheq-merc-4)
  (traces
    ((recv
       (enc n cost item merc-conf ncm (hash n bank-conf-decommit)
         (sign (order c m b cost for-bank) (privk "sig" c))
         (pubk "enc" m)))
      (send
        (enc
          (payreq c m b (hash cost n) (hash ncm item merc-conf) mtr
            (cat (sign (order c m b cost for-bank) (privk "sig" c))
              for-bank)) (pubk "enc" b)))
      (recv
        (enc bank-conf-decommit
          (sign
            (bconf
              (hash c m b n cost (hash n (hash ncm item merc-conf))) btr
              mtr) (privk "sig" b)) (pubk "enc" m)))
      (send
        (sign
          (bconf (hash c m b n cost (hash n (hash ncm item merc-conf)))
            btr mtr) (privk "sig" b)))))
  (label 47)
  (parent 46)
  (unrealized (0 2))
  (maps
    ((0)
      ((for-bank for-bank)
        (bank-conf-commit (hash n bank-conf-decommit))
        (bank-conf-decommit bank-conf-decommit) (cost cost) (n n)
        (ncm ncm) (item item) (merc-conf merc-conf) (btr btr) (mtr mtr)
        (c c) (m m) (b b))))
  (origs (mtr (0 1)))
  (comment "1 in cohort - 1 not yet seen"))

(defskeleton minipay
  (vars (bank-conf-decommit mesg) (account acct) (cost amount)
    (n ncm ncb data) (item merchandise)
    (merc-conf btr mtr bank-conf btr-0 text) (c m b name))
  (defstrand merc 4
    (for-bank
      (enc n cost account bank-conf ncb
        (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
    (bank-conf-commit (hash n bank-conf-decommit))
    (bank-conf-decommit bank-conf-decommit) (cost cost) (n n) (ncm ncm)
    (item item) (merc-conf merc-conf) (btr btr) (mtr mtr) (c c) (m m)
    (b b))
  (defstrand bank 2 (merc-conf-decommit (hash ncm item merc-conf))
    (account account) (cost cost) (n n) (ncb ncb) (bank-conf bank-conf)
    (btr btr-0) (mtr mtr) (c c) (m m) (b b))
  (precedes ((0 1) (1 0)) ((1 1) (0 2)))
  (non-orig (privk "enc" m) (privk "enc" b) (privk "sig" m)
    (privk "sig" b))
  (uniq-orig mtr btr-0)
  (goals
    (forall
      ((for-bank bank-conf-commit bank-conf-decommit mesg) (cost amount)
        (n ncm data) (item merchandise) (merc-conf btr mtr text)
        (c m b name) (z strd))
      (implies
        (and (p "merc" z 4) (p "merc" "for-bank" z for-bank)
          (p "merc" "bank-conf-commit" z bank-conf-commit)
          (p "merc" "bank-conf-decommit" z bank-conf-decommit)
          (p "merc" "cost" z cost) (p "merc" "n" z n)
          (p "merc" "ncm" z ncm) (p "merc" "item" z item)
          (p "merc" "merc-conf" z merc-conf) (p "merc" "btr" z btr)
          (p "merc" "mtr" z mtr) (p "merc" "c" z c) (p "merc" "m" z m)
          (p "merc" "b" z b) (non (privk "enc" m)) (non (privk "enc" b))
          (non (privk "sig" m)) (non (privk "sig" b)) (uniq-at mtr z 1))
        (exists ((account acct) (ncb data) (bank-conf text) (z-0 strd))
          (and
            (= for-bank
              (enc n cost account bank-conf ncb
                (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
            (= bank-conf-commit (hash n (hash ncb bank-conf)))
            (= bank-conf-decommit (hash ncb bank-conf)) (p "bank" z-0 2)
            (p "merc" "for-bank" z
              (enc n cost account bank-conf ncb
                (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
            (p "merc" "bank-conf-commit" z
              (hash n (hash ncb bank-conf)))
            (p "merc" "bank-conf-decommit" z (hash ncb bank-conf))
            (p "bank" "merc-conf-decommit" z-0
              (hash ncm item merc-conf))
            (p "bank" "account" z-0 account) (p "bank" "cost" z-0 cost)
            (p "bank" "n" z-0 n) (p "bank" "ncb" z-0 ncb)
            (p "bank" "bank-conf" z-0 bank-conf)
            (p "bank" "btr" z-0 btr) (p "bank" "mtr" z-0 mtr)
            (p "bank" "c" z-0 c) (p "bank" "m" z-0 m)
            (p "bank" "b" z-0 b) (prec z 1 z-0 0) (prec z-0 1 z 2)
            (uniq-at btr z-0 1))))))
  (operation nonce-test (added-strand bank 2) mtr (0 2)
    (enc
      (payreq c m b (hash cost n) (hash ncm item merc-conf) mtr
        (cat
          (sign
            (order c m b cost
              (enc n cost account bank-conf ncb
                (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
            (privk "sig" c))
          (enc n cost account bank-conf ncb
            (hash n (hash ncm item merc-conf)) (pubk "enc" b))))
      (pubk "enc" b)))
  (strand-map 0)
  (traces
    ((recv
       (enc n cost item merc-conf ncm (hash n bank-conf-decommit)
         (sign
           (order c m b cost
             (enc n cost account bank-conf ncb
               (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
           (privk "sig" c)) (pubk "enc" m)))
      (send
        (enc
          (payreq c m b (hash cost n) (hash ncm item merc-conf) mtr
            (cat
              (sign
                (order c m b cost
                  (enc n cost account bank-conf ncb
                    (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
                (privk "sig" c))
              (enc n cost account bank-conf ncb
                (hash n (hash ncm item merc-conf)) (pubk "enc" b))))
          (pubk "enc" b)))
      (recv
        (enc bank-conf-decommit
          (sign
            (bconf
              (hash c m b n cost (hash n (hash ncm item merc-conf))) btr
              mtr) (privk "sig" b)) (pubk "enc" m)))
      (send
        (sign
          (bconf (hash c m b n cost (hash n (hash ncm item merc-conf)))
            btr mtr) (privk "sig" b))))
    ((recv
       (enc
         (payreq c m b (hash cost n) (hash ncm item merc-conf) mtr
           (cat
             (sign
               (order c m b cost
                 (enc n cost account bank-conf ncb
                   (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
               (privk "sig" c))
             (enc n cost account bank-conf ncb
               (hash n (hash ncm item merc-conf)) (pubk "enc" b))))
         (pubk "enc" b)))
      (send
        (enc (hash ncb bank-conf)
          (sign
            (bconf
              (hash c m b n cost (hash n (hash ncm item merc-conf)))
              btr-0 mtr) (privk "sig" b)) (pubk "enc" m)))))
  (label 48)
  (parent 47)
  (unrealized (0 2))
  (maps
    ((0)
      ((for-bank
         (enc n cost account bank-conf ncb
           (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
        (bank-conf-commit (hash n bank-conf-decommit))
        (bank-conf-decommit bank-conf-decommit) (cost cost) (n n)
        (ncm ncm) (item item) (merc-conf merc-conf) (btr btr) (mtr mtr)
        (c c) (m m) (b b))))
  (comment "1 in cohort - 1 not yet seen"))

(defskeleton minipay
  (vars (account acct) (cost amount) (n ncm ncb data) (item merchandise)
    (merc-conf mtr bank-conf btr text) (c m b name))
  (defstrand merc 4
    (for-bank
      (enc n cost account bank-conf ncb
        (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
    (bank-conf-commit (hash n (hash ncb bank-conf)))
    (bank-conf-decommit (hash ncb bank-conf)) (cost cost) (n n)
    (ncm ncm) (item item) (merc-conf merc-conf) (btr btr) (mtr mtr)
    (c c) (m m) (b b))
  (defstrand bank 2 (merc-conf-decommit (hash ncm item merc-conf))
    (account account) (cost cost) (n n) (ncb ncb) (bank-conf bank-conf)
    (btr btr) (mtr mtr) (c c) (m m) (b b))
  (precedes ((0 1) (1 0)) ((1 1) (0 2)))
  (non-orig (privk "enc" m) (privk "enc" b) (privk "sig" m)
    (privk "sig" b))
  (uniq-orig mtr btr)
  (goals
    (forall
      ((for-bank bank-conf-commit bank-conf-decommit mesg) (cost amount)
        (n ncm data) (item merchandise) (merc-conf btr mtr text)
        (c m b name) (z strd))
      (implies
        (and (p "merc" z 4) (p "merc" "for-bank" z for-bank)
          (p "merc" "bank-conf-commit" z bank-conf-commit)
          (p "merc" "bank-conf-decommit" z bank-conf-decommit)
          (p "merc" "cost" z cost) (p "merc" "n" z n)
          (p "merc" "ncm" z ncm) (p "merc" "item" z item)
          (p "merc" "merc-conf" z merc-conf) (p "merc" "btr" z btr)
          (p "merc" "mtr" z mtr) (p "merc" "c" z c) (p "merc" "m" z m)
          (p "merc" "b" z b) (non (privk "enc" m)) (non (privk "enc" b))
          (non (privk "sig" m)) (non (privk "sig" b)) (uniq-at mtr z 1))
        (exists ((account acct) (ncb data) (bank-conf text) (z-0 strd))
          (and
            (= for-bank
              (enc n cost account bank-conf ncb
                (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
            (= bank-conf-commit (hash n (hash ncb bank-conf)))
            (= bank-conf-decommit (hash ncb bank-conf)) (p "bank" z-0 2)
            (p "merc" "for-bank" z
              (enc n cost account bank-conf ncb
                (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
            (p "merc" "bank-conf-commit" z
              (hash n (hash ncb bank-conf)))
            (p "merc" "bank-conf-decommit" z (hash ncb bank-conf))
            (p "bank" "merc-conf-decommit" z-0
              (hash ncm item merc-conf))
            (p "bank" "account" z-0 account) (p "bank" "cost" z-0 cost)
            (p "bank" "n" z-0 n) (p "bank" "ncb" z-0 ncb)
            (p "bank" "bank-conf" z-0 bank-conf)
            (p "bank" "btr" z-0 btr) (p "bank" "mtr" z-0 mtr)
            (p "bank" "c" z-0 c) (p "bank" "m" z-0 m)
            (p "bank" "b" z-0 b) (prec z 1 z-0 0) (prec z-0 1 z 2)
            (uniq-at btr z-0 1))))))
  (operation nonce-test
    (contracted (bank-conf-decommit (hash ncb bank-conf)) (btr-0 btr))
    mtr (0 2)
    (enc (hash ncb bank-conf)
      (sign
        (bconf (hash c m b n cost (hash n (hash ncm item merc-conf)))
          btr mtr) (privk "sig" b)) (pubk "enc" m))
    (enc
      (payreq c m b (hash cost n) (hash ncm item merc-conf) mtr
        (cat
          (sign
            (order c m b cost
              (enc n cost account bank-conf ncb
                (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
            (privk "sig" c))
          (enc n cost account bank-conf ncb
            (hash n (hash ncm item merc-conf)) (pubk "enc" b))))
      (pubk "enc" b)))
  (strand-map 0 1)
  (traces
    ((recv
       (enc n cost item merc-conf ncm (hash n (hash ncb bank-conf))
         (sign
           (order c m b cost
             (enc n cost account bank-conf ncb
               (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
           (privk "sig" c)) (pubk "enc" m)))
      (send
        (enc
          (payreq c m b (hash cost n) (hash ncm item merc-conf) mtr
            (cat
              (sign
                (order c m b cost
                  (enc n cost account bank-conf ncb
                    (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
                (privk "sig" c))
              (enc n cost account bank-conf ncb
                (hash n (hash ncm item merc-conf)) (pubk "enc" b))))
          (pubk "enc" b)))
      (recv
        (enc (hash ncb bank-conf)
          (sign
            (bconf
              (hash c m b n cost (hash n (hash ncm item merc-conf))) btr
              mtr) (privk "sig" b)) (pubk "enc" m)))
      (send
        (sign
          (bconf (hash c m b n cost (hash n (hash ncm item merc-conf)))
            btr mtr) (privk "sig" b))))
    ((recv
       (enc
         (payreq c m b (hash cost n) (hash ncm item merc-conf) mtr
           (cat
             (sign
               (order c m b cost
                 (enc n cost account bank-conf ncb
                   (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
               (privk "sig" c))
             (enc n cost account bank-conf ncb
               (hash n (hash ncm item merc-conf)) (pubk "enc" b))))
         (pubk "enc" b)))
      (send
        (enc (hash ncb bank-conf)
          (sign
            (bconf
              (hash c m b n cost (hash n (hash ncm item merc-conf))) btr
              mtr) (privk "sig" b)) (pubk "enc" m)))))
  (label 49)
  (parent 48)
  (realized)
  (shape)
  (satisfies yes)
  (maps
    ((0)
      ((for-bank
         (enc n cost account bank-conf ncb
           (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
        (bank-conf-commit (hash n (hash ncb bank-conf)))
        (bank-conf-decommit (hash ncb bank-conf)) (cost cost) (n n)
        (ncm ncm) (item item) (merc-conf merc-conf) (btr btr) (mtr mtr)
        (c c) (m m) (b b))))
  (origs (btr (1 1)) (mtr (0 1))))

(comment "Nothing left to do")

(defprotocol minipay basic
  (defrole cust
    (vars (c m b name) (cost amount) (item merchandise)
      (merc-conf bank-conf btr mtr text) (account acct)
      (n ncb ncm data))
    (trace
      (send
        (enc n cost item merc-conf ncm (hash n (hash ncb bank-conf))
          (sign
            (order c m b cost
              (enc n cost account bank-conf ncb
                (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
            (privk "sig" c)) (pubk "enc" m)))
      (recv
        (sign
          (bconf (hash c m b n cost (hash n (hash ncm item merc-conf)))
            btr mtr) (privk "sig" b)))
      (recv
        (sign
          (mconf (hash c m b n item cost (hash n (hash ncb bank-conf)))
            btr mtr) (privk "sig" m))))
    (facts (neq n ncb) (neq n ncm) (neq ncm ncb)))
  (defrole merc
    (vars (c m b name) (cost amount) (item merchandise)
      (merc-conf btr mtr text) (n ncm data)
      (for-bank bank-conf-commit bank-conf-decommit mesg))
    (trace
      (recv
        (enc n cost item merc-conf ncm bank-conf-commit
          (sign (order c m b cost for-bank) (privk "sig" c))
          (pubk "enc" m)))
      (send
        (enc
          (payreq c m b (hash cost n) (hash ncm item merc-conf) mtr
            (cat (sign (order c m b cost for-bank) (privk "sig" c))
              for-bank)) (pubk "enc" b)))
      (recv
        (enc bank-conf-decommit
          (sign
            (bconf
              (hash c m b n cost (hash n (hash ncm item merc-conf))) btr
              mtr) (privk "sig" b)) (pubk "enc" m)))
      (send
        (sign
          (bconf (hash c m b n cost (hash n (hash ncm item merc-conf)))
            btr mtr) (privk "sig" b)))
      (send
        (sign
          (mconf (hash c m b n item cost (hash n bank-conf-decommit))
            btr mtr) (privk "sig" m))))
    (uniq-orig mtr))
  (defrole bank
    (vars (c m b name) (cost amount) (bank-conf btr mtr text)
      (merc-conf-decommit mesg) (account acct) (n ncb data))
    (trace
      (recv
        (enc
          (payreq c m b (hash cost n) merc-conf-decommit mtr
            (cat
              (sign
                (order c m b cost
                  (enc n cost account bank-conf ncb
                    (hash n merc-conf-decommit) (pubk "enc" b)))
                (privk "sig" c))
              (enc n cost account bank-conf ncb
                (hash n merc-conf-decommit) (pubk "enc" b))))
          (pubk "enc" b)))
      (send
        (enc (hash ncb bank-conf)
          (sign
            (bconf (hash c m b n cost (hash n merc-conf-decommit)) btr
              mtr) (privk "sig" b)) (pubk "enc" m))))
    (uniq-orig btr))
  (defrule cheq-merc-4
    (forall
      ((z strd) (n data) (bank-conf-decommit bank-conf-commit mesg))
      (implies
        (and (p "merc" z (idx 4)) (p "merc" "n" z n)
          (p "merc" "bank-conf-decommit" z bank-conf-decommit)
          (p "merc" "bank-conf-commit" z bank-conf-commit))
        (= bank-conf-commit (hash n bank-conf-decommit)))))
  (defgenrule neqRl_indx
    (forall ((x indx)) (implies (fact neq x x) (false))))
  (defgenrule neqRl_strd
    (forall ((x strd)) (implies (fact neq x x) (false))))
  (defgenrule neqRl_mesg
    (forall ((x mesg)) (implies (fact neq x x) (false))))
  (defgenrule fact-cust-neq2
    (forall ((z strd) (ncb n data))
      (implies
        (and (p "cust" z (idx 1)) (p "cust" "n" z n)
          (p "cust" "ncb" z ncb)) (fact neq n ncb))))
  (defgenrule fact-cust-neq1
    (forall ((z strd) (ncm n data))
      (implies
        (and (p "cust" z (idx 1)) (p "cust" "n" z n)
          (p "cust" "ncm" z ncm)) (fact neq n ncm))))
  (defgenrule fact-cust-neq0
    (forall ((z strd) (ncb ncm data))
      (implies
        (and (p "cust" z (idx 1)) (p "cust" "ncm" z ncm)
          (p "cust" "ncb" z ncb)) (fact neq ncm ncb))))
  (defgenrule neqRl_indx
    (forall ((x indx)) (implies (fact neq x x) (false))))
  (defgenrule neqRl_strd
    (forall ((x strd)) (implies (fact neq x x) (false))))
  (defgenrule neqRl_mesg
    (forall ((x mesg)) (implies (fact neq x x) (false))))
  (defgenrule fact-cust-neq2
    (forall ((z strd) (ncb n data))
      (implies
        (and (p "cust" z (idx 1)) (p "cust" "n" z n)
          (p "cust" "ncb" z ncb)) (fact neq n ncb))))
  (defgenrule fact-cust-neq1
    (forall ((z strd) (ncm n data))
      (implies
        (and (p "cust" z (idx 1)) (p "cust" "n" z n)
          (p "cust" "ncm" z ncm)) (fact neq n ncm))))
  (defgenrule fact-cust-neq0
    (forall ((z strd) (ncb ncm data))
      (implies
        (and (p "cust" z (idx 1)) (p "cust" "ncm" z ncm)
          (p "cust" "ncb" z ncb)) (fact neq ncm ncb))))
  (lang (acct atom) (amount atom) (merchandise atom) (sign sign)
    (order (tuple 5)) (bconf (tuple 3)) (mconf (tuple 3))
    (payreq (tuple 7))))

(defskeleton minipay
  (vars (for-bank bank-conf-commit bank-conf-decommit mesg)
    (cost amount) (n ncm data) (item merchandise)
    (merc-conf btr mtr text) (c m b name))
  (defstrand merc 4 (for-bank for-bank)
    (bank-conf-commit bank-conf-commit)
    (bank-conf-decommit bank-conf-decommit) (cost cost) (n n) (ncm ncm)
    (item item) (merc-conf merc-conf) (btr btr) (mtr mtr) (c c) (m m)
    (b b))
  (non-orig (privk "sig" b))
  (uniq-orig mtr)
  (goals
    (forall
      ((for-bank bank-conf-commit bank-conf-decommit mesg) (cost amount)
        (n ncm data) (item merchandise) (merc-conf btr mtr text)
        (c m b name) (z strd))
      (implies
        (and (p "merc" z 4) (p "merc" "for-bank" z for-bank)
          (p "merc" "bank-conf-commit" z bank-conf-commit)
          (p "merc" "bank-conf-decommit" z bank-conf-decommit)
          (p "merc" "cost" z cost) (p "merc" "n" z n)
          (p "merc" "ncm" z ncm) (p "merc" "item" z item)
          (p "merc" "merc-conf" z merc-conf) (p "merc" "btr" z btr)
          (p "merc" "mtr" z mtr) (p "merc" "c" z c) (p "merc" "m" z m)
          (p "merc" "b" z b) (non (privk "sig" b)) (uniq-at mtr z 1))
        (exists ((account acct) (ncb data) (bank-conf text) (z-0 strd))
          (and (= bank-conf-commit (hash n bank-conf-decommit))
            (p "bank" z-0 2)
            (p "merc" "bank-conf-commit" z (hash n bank-conf-decommit))
            (p "bank" "merc-conf-decommit" z-0
              (hash ncm item merc-conf))
            (p "bank" "account" z-0 account) (p "bank" "cost" z-0 cost)
            (p "bank" "n" z-0 n) (p "bank" "ncb" z-0 ncb)
            (p "bank" "bank-conf" z-0 bank-conf)
            (p "bank" "btr" z-0 btr) (p "bank" "mtr" z-0 mtr)
            (p "bank" "c" z-0 c) (p "bank" "m" z-0 m)
            (p "bank" "b" z-0 b) (prec z 1 z-0 0) (prec z-0 1 z 2)
            (uniq-at btr z-0 1))))))
  (traces
    ((recv
       (enc n cost item merc-conf ncm bank-conf-commit
         (sign (order c m b cost for-bank) (privk "sig" c))
         (pubk "enc" m)))
      (send
        (enc
          (payreq c m b (hash cost n) (hash ncm item merc-conf) mtr
            (cat (sign (order c m b cost for-bank) (privk "sig" c))
              for-bank)) (pubk "enc" b)))
      (recv
        (enc bank-conf-decommit
          (sign
            (bconf
              (hash c m b n cost (hash n (hash ncm item merc-conf))) btr
              mtr) (privk "sig" b)) (pubk "enc" m)))
      (send
        (sign
          (bconf (hash c m b n cost (hash n (hash ncm item merc-conf)))
            btr mtr) (privk "sig" b)))))
  (label 50)
  (unrealized (0 2))
  (maps
    ((0)
      ((for-bank for-bank) (bank-conf-commit bank-conf-commit)
        (bank-conf-decommit bank-conf-decommit) (cost cost) (n n)
        (ncm ncm) (item item) (merc-conf merc-conf) (btr btr) (mtr mtr)
        (c c) (m m) (b b))))
  (origs (mtr (0 1)))
  (comment "Not closed under rules"))

(defskeleton minipay
  (vars (for-bank bank-conf-decommit mesg) (cost amount) (n ncm data)
    (item merchandise) (merc-conf btr mtr text) (c m b name))
  (defstrand merc 4 (for-bank for-bank)
    (bank-conf-commit (hash n bank-conf-decommit))
    (bank-conf-decommit bank-conf-decommit) (cost cost) (n n) (ncm ncm)
    (item item) (merc-conf merc-conf) (btr btr) (mtr mtr) (c c) (m m)
    (b b))
  (non-orig (privk "sig" b))
  (uniq-orig mtr)
  (goals
    (forall
      ((for-bank bank-conf-commit bank-conf-decommit mesg) (cost amount)
        (n ncm data) (item merchandise) (merc-conf btr mtr text)
        (c m b name) (z strd))
      (implies
        (and (p "merc" z 4) (p "merc" "for-bank" z for-bank)
          (p "merc" "bank-conf-commit" z bank-conf-commit)
          (p "merc" "bank-conf-decommit" z bank-conf-decommit)
          (p "merc" "cost" z cost) (p "merc" "n" z n)
          (p "merc" "ncm" z ncm) (p "merc" "item" z item)
          (p "merc" "merc-conf" z merc-conf) (p "merc" "btr" z btr)
          (p "merc" "mtr" z mtr) (p "merc" "c" z c) (p "merc" "m" z m)
          (p "merc" "b" z b) (non (privk "sig" b)) (uniq-at mtr z 1))
        (exists ((account acct) (ncb data) (bank-conf text) (z-0 strd))
          (and (= bank-conf-commit (hash n bank-conf-decommit))
            (p "bank" z-0 2)
            (p "merc" "bank-conf-commit" z (hash n bank-conf-decommit))
            (p "bank" "merc-conf-decommit" z-0
              (hash ncm item merc-conf))
            (p "bank" "account" z-0 account) (p "bank" "cost" z-0 cost)
            (p "bank" "n" z-0 n) (p "bank" "ncb" z-0 ncb)
            (p "bank" "bank-conf" z-0 bank-conf)
            (p "bank" "btr" z-0 btr) (p "bank" "mtr" z-0 mtr)
            (p "bank" "c" z-0 c) (p "bank" "m" z-0 m)
            (p "bank" "b" z-0 b) (prec z 1 z-0 0) (prec z-0 1 z 2)
            (uniq-at btr z-0 1))))))
  (rule cheq-merc-4)
  (traces
    ((recv
       (enc n cost item merc-conf ncm (hash n bank-conf-decommit)
         (sign (order c m b cost for-bank) (privk "sig" c))
         (pubk "enc" m)))
      (send
        (enc
          (payreq c m b (hash cost n) (hash ncm item merc-conf) mtr
            (cat (sign (order c m b cost for-bank) (privk "sig" c))
              for-bank)) (pubk "enc" b)))
      (recv
        (enc bank-conf-decommit
          (sign
            (bconf
              (hash c m b n cost (hash n (hash ncm item merc-conf))) btr
              mtr) (privk "sig" b)) (pubk "enc" m)))
      (send
        (sign
          (bconf (hash c m b n cost (hash n (hash ncm item merc-conf)))
            btr mtr) (privk "sig" b)))))
  (label 51)
  (parent 50)
  (unrealized (0 2))
  (maps
    ((0)
      ((for-bank for-bank)
        (bank-conf-commit (hash n bank-conf-decommit))
        (bank-conf-decommit bank-conf-decommit) (cost cost) (n n)
        (ncm ncm) (item item) (merc-conf merc-conf) (btr btr) (mtr mtr)
        (c c) (m m) (b b))))
  (origs (mtr (0 1)))
  (comment "1 in cohort - 1 not yet seen"))

(defskeleton minipay
  (vars (for-bank bank-conf-decommit mesg) (account acct) (cost amount)
    (n ncm ncb data) (item merchandise)
    (merc-conf btr mtr bank-conf text) (c m b name))
  (defstrand merc 4 (for-bank for-bank)
    (bank-conf-commit (hash n bank-conf-decommit))
    (bank-conf-decommit bank-conf-decommit) (cost cost) (n n) (ncm ncm)
    (item item) (merc-conf merc-conf) (btr btr) (mtr mtr) (c c) (m m)
    (b b))
  (defstrand bank 2 (merc-conf-decommit (hash ncm item merc-conf))
    (account account) (cost cost) (n n) (ncb ncb) (bank-conf bank-conf)
    (btr btr) (mtr mtr) (c c) (m m) (b b))
  (precedes ((0 1) (1 0)) ((1 1) (0 2)))
  (non-orig (privk "sig" b))
  (uniq-orig btr mtr)
  (goals
    (forall
      ((for-bank bank-conf-commit bank-conf-decommit mesg) (cost amount)
        (n ncm data) (item merchandise) (merc-conf btr mtr text)
        (c m b name) (z strd))
      (implies
        (and (p "merc" z 4) (p "merc" "for-bank" z for-bank)
          (p "merc" "bank-conf-commit" z bank-conf-commit)
          (p "merc" "bank-conf-decommit" z bank-conf-decommit)
          (p "merc" "cost" z cost) (p "merc" "n" z n)
          (p "merc" "ncm" z ncm) (p "merc" "item" z item)
          (p "merc" "merc-conf" z merc-conf) (p "merc" "btr" z btr)
          (p "merc" "mtr" z mtr) (p "merc" "c" z c) (p "merc" "m" z m)
          (p "merc" "b" z b) (non (privk "sig" b)) (uniq-at mtr z 1))
        (exists ((account acct) (ncb data) (bank-conf text) (z-0 strd))
          (and (= bank-conf-commit (hash n bank-conf-decommit))
            (p "bank" z-0 2)
            (p "merc" "bank-conf-commit" z (hash n bank-conf-decommit))
            (p "bank" "merc-conf-decommit" z-0
              (hash ncm item merc-conf))
            (p "bank" "account" z-0 account) (p "bank" "cost" z-0 cost)
            (p "bank" "n" z-0 n) (p "bank" "ncb" z-0 ncb)
            (p "bank" "bank-conf" z-0 bank-conf)
            (p "bank" "btr" z-0 btr) (p "bank" "mtr" z-0 mtr)
            (p "bank" "c" z-0 c) (p "bank" "m" z-0 m)
            (p "bank" "b" z-0 b) (prec z 1 z-0 0) (prec z-0 1 z 2)
            (uniq-at btr z-0 1))))))
  (operation encryption-test (added-strand bank 2)
    (sign
      (bconf (hash c m b n cost (hash n (hash ncm item merc-conf))) btr
        mtr) (privk "sig" b)) (0 2))
  (strand-map 0)
  (traces
    ((recv
       (enc n cost item merc-conf ncm (hash n bank-conf-decommit)
         (sign (order c m b cost for-bank) (privk "sig" c))
         (pubk "enc" m)))
      (send
        (enc
          (payreq c m b (hash cost n) (hash ncm item merc-conf) mtr
            (cat (sign (order c m b cost for-bank) (privk "sig" c))
              for-bank)) (pubk "enc" b)))
      (recv
        (enc bank-conf-decommit
          (sign
            (bconf
              (hash c m b n cost (hash n (hash ncm item merc-conf))) btr
              mtr) (privk "sig" b)) (pubk "enc" m)))
      (send
        (sign
          (bconf (hash c m b n cost (hash n (hash ncm item merc-conf)))
            btr mtr) (privk "sig" b))))
    ((recv
       (enc
         (payreq c m b (hash cost n) (hash ncm item merc-conf) mtr
           (cat
             (sign
               (order c m b cost
                 (enc n cost account bank-conf ncb
                   (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
               (privk "sig" c))
             (enc n cost account bank-conf ncb
               (hash n (hash ncm item merc-conf)) (pubk "enc" b))))
         (pubk "enc" b)))
      (send
        (enc (hash ncb bank-conf)
          (sign
            (bconf
              (hash c m b n cost (hash n (hash ncm item merc-conf))) btr
              mtr) (privk "sig" b)) (pubk "enc" m)))))
  (label 52)
  (parent 51)
  (realized)
  (shape)
  (satisfies yes)
  (maps
    ((0)
      ((for-bank for-bank)
        (bank-conf-commit (hash n bank-conf-decommit))
        (bank-conf-decommit bank-conf-decommit) (cost cost) (n n)
        (ncm ncm) (item item) (merc-conf merc-conf) (btr btr) (mtr mtr)
        (c c) (m m) (b b))))
  (origs (btr (1 1)) (mtr (0 1))))

(comment "Nothing left to do")

(defprotocol minipay basic
  (defrole cust
    (vars (c m b name) (cost amount) (item merchandise)
      (merc-conf bank-conf btr mtr text) (account acct)
      (n ncb ncm data))
    (trace
      (send
        (enc n cost item merc-conf ncm (hash n (hash ncb bank-conf))
          (sign
            (order c m b cost
              (enc n cost account bank-conf ncb
                (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
            (privk "sig" c)) (pubk "enc" m)))
      (recv
        (sign
          (bconf (hash c m b n cost (hash n (hash ncm item merc-conf)))
            btr mtr) (privk "sig" b)))
      (recv
        (sign
          (mconf (hash c m b n item cost (hash n (hash ncb bank-conf)))
            btr mtr) (privk "sig" m))))
    (facts (neq n ncb) (neq n ncm) (neq ncm ncb)))
  (defrole merc
    (vars (c m b name) (cost amount) (item merchandise)
      (merc-conf btr mtr text) (n ncm data)
      (for-bank bank-conf-commit bank-conf-decommit mesg))
    (trace
      (recv
        (enc n cost item merc-conf ncm bank-conf-commit
          (sign (order c m b cost for-bank) (privk "sig" c))
          (pubk "enc" m)))
      (send
        (enc
          (payreq c m b (hash cost n) (hash ncm item merc-conf) mtr
            (cat (sign (order c m b cost for-bank) (privk "sig" c))
              for-bank)) (pubk "enc" b)))
      (recv
        (enc bank-conf-decommit
          (sign
            (bconf
              (hash c m b n cost (hash n (hash ncm item merc-conf))) btr
              mtr) (privk "sig" b)) (pubk "enc" m)))
      (send
        (sign
          (bconf (hash c m b n cost (hash n (hash ncm item merc-conf)))
            btr mtr) (privk "sig" b)))
      (send
        (sign
          (mconf (hash c m b n item cost (hash n bank-conf-decommit))
            btr mtr) (privk "sig" m))))
    (uniq-orig mtr))
  (defrole bank
    (vars (c m b name) (cost amount) (bank-conf btr mtr text)
      (merc-conf-decommit mesg) (account acct) (n ncb data))
    (trace
      (recv
        (enc
          (payreq c m b (hash cost n) merc-conf-decommit mtr
            (cat
              (sign
                (order c m b cost
                  (enc n cost account bank-conf ncb
                    (hash n merc-conf-decommit) (pubk "enc" b)))
                (privk "sig" c))
              (enc n cost account bank-conf ncb
                (hash n merc-conf-decommit) (pubk "enc" b))))
          (pubk "enc" b)))
      (send
        (enc (hash ncb bank-conf)
          (sign
            (bconf (hash c m b n cost (hash n merc-conf-decommit)) btr
              mtr) (privk "sig" b)) (pubk "enc" m))))
    (uniq-orig btr))
  (defrule cheq-merc-4
    (forall
      ((z strd) (n data) (bank-conf-decommit bank-conf-commit mesg))
      (implies
        (and (p "merc" z (idx 4)) (p "merc" "n" z n)
          (p "merc" "bank-conf-decommit" z bank-conf-decommit)
          (p "merc" "bank-conf-commit" z bank-conf-commit))
        (= bank-conf-commit (hash n bank-conf-decommit)))))
  (defgenrule neqRl_indx
    (forall ((x indx)) (implies (fact neq x x) (false))))
  (defgenrule neqRl_strd
    (forall ((x strd)) (implies (fact neq x x) (false))))
  (defgenrule neqRl_mesg
    (forall ((x mesg)) (implies (fact neq x x) (false))))
  (defgenrule fact-cust-neq2
    (forall ((z strd) (ncb n data))
      (implies
        (and (p "cust" z (idx 1)) (p "cust" "n" z n)
          (p "cust" "ncb" z ncb)) (fact neq n ncb))))
  (defgenrule fact-cust-neq1
    (forall ((z strd) (ncm n data))
      (implies
        (and (p "cust" z (idx 1)) (p "cust" "n" z n)
          (p "cust" "ncm" z ncm)) (fact neq n ncm))))
  (defgenrule fact-cust-neq0
    (forall ((z strd) (ncb ncm data))
      (implies
        (and (p "cust" z (idx 1)) (p "cust" "ncm" z ncm)
          (p "cust" "ncb" z ncb)) (fact neq ncm ncb))))
  (defgenrule neqRl_indx
    (forall ((x indx)) (implies (fact neq x x) (false))))
  (defgenrule neqRl_strd
    (forall ((x strd)) (implies (fact neq x x) (false))))
  (defgenrule neqRl_mesg
    (forall ((x mesg)) (implies (fact neq x x) (false))))
  (defgenrule fact-cust-neq2
    (forall ((z strd) (ncb n data))
      (implies
        (and (p "cust" z (idx 1)) (p "cust" "n" z n)
          (p "cust" "ncb" z ncb)) (fact neq n ncb))))
  (defgenrule fact-cust-neq1
    (forall ((z strd) (ncm n data))
      (implies
        (and (p "cust" z (idx 1)) (p "cust" "n" z n)
          (p "cust" "ncm" z ncm)) (fact neq n ncm))))
  (defgenrule fact-cust-neq0
    (forall ((z strd) (ncb ncm data))
      (implies
        (and (p "cust" z (idx 1)) (p "cust" "ncm" z ncm)
          (p "cust" "ncb" z ncb)) (fact neq ncm ncb))))
  (lang (acct atom) (amount atom) (merchandise atom) (sign sign)
    (order (tuple 5)) (bconf (tuple 3)) (mconf (tuple 3))
    (payreq (tuple 7))))

(defskeleton minipay
  (vars (for-bank bank-conf-commit mesg) (cost amount) (n ncm data)
    (item merchandise) (merc-conf text) (c m b name))
  (defstrand merc 1 (for-bank for-bank)
    (bank-conf-commit bank-conf-commit) (cost cost) (n n) (ncm ncm)
    (item item) (merc-conf merc-conf) (c c) (m m) (b b))
  (non-orig (privk "enc" m) (privk "sig" c))
  (goals
    (forall
      ((for-bank bank-conf-commit mesg) (cost amount) (n ncm data)
        (item merchandise) (merc-conf text) (c m b name) (z strd))
      (implies
        (and (p "merc" z 1) (p "merc" "for-bank" z for-bank)
          (p "merc" "bank-conf-commit" z bank-conf-commit)
          (p "merc" "cost" z cost) (p "merc" "n" z n)
          (p "merc" "ncm" z ncm) (p "merc" "item" z item)
          (p "merc" "merc-conf" z merc-conf) (p "merc" "c" z c)
          (p "merc" "m" z m) (p "merc" "b" z b) (non (privk "enc" m))
          (non (privk "sig" c)))
        (or
          (exists
            ((account acct) (ncb data) (bank-conf text) (z-0 strd))
            (and
              (= for-bank
                (enc n cost account bank-conf ncb
                  (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
              (= bank-conf-commit (hash n (hash ncb bank-conf)))
              (p "cust" z-0 1)
              (p "merc" "for-bank" z
                (enc n cost account bank-conf ncb
                  (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
              (p "merc" "bank-conf-commit" z
                (hash n (hash ncb bank-conf)))
              (p "cust" "account" z-0 account)
              (p "cust" "cost" z-0 cost) (p "cust" "n" z-0 n)
              (p "cust" "ncb" z-0 ncb) (p "cust" "ncm" z-0 ncm)
              (p "cust" "item" z-0 item)
              (p "cust" "merc-conf" z-0 merc-conf)
              (p "cust" "bank-conf" z-0 bank-conf) (p "cust" "c" z-0 c)
              (p "cust" "m" z-0 m) (p "cust" "b" z-0 b) (prec z-0 0 z 0)
              (fact neq n ncb) (fact neq n ncm) (fact neq ncm ncb)))
          (exists
            ((account acct) (n-0 ncb ncm-0 data) (item-0 merchandise)
              (merc-conf-0 bank-conf mtr text) (z-0 z-1 strd))
            (and
              (= for-bank
                (enc n-0 cost account bank-conf ncb
                  (hash n-0 (hash ncm-0 item-0 merc-conf-0))
                  (pubk "enc" b))) (p "cust" z-0 1) (p "merc" z-1 2)
              (p "merc" "for-bank" z
                (enc n-0 cost account bank-conf ncb
                  (hash n-0 (hash ncm-0 item-0 merc-conf-0))
                  (pubk "enc" b))) (p "cust" "account" z-0 account)
              (p "cust" "cost" z-0 cost) (p "cust" "n" z-0 n-0)
              (p "cust" "ncb" z-0 ncb) (p "cust" "ncm" z-0 ncm-0)
              (p "cust" "item" z-0 item-0)
              (p "cust" "merc-conf" z-0 merc-conf-0)
              (p "cust" "bank-conf" z-0 bank-conf) (p "cust" "c" z-0 c)
              (p "cust" "m" z-0 m) (p "cust" "b" z-0 b)
              (p "merc" "for-bank" z-1
                (enc n-0 cost account bank-conf ncb
                  (hash n-0 (hash ncm-0 item-0 merc-conf-0))
                  (pubk "enc" b)))
              (p "merc" "bank-conf-commit" z-1
                (hash n-0 (hash ncb bank-conf)))
              (p "merc" "cost" z-1 cost) (p "merc" "n" z-1 n-0)
              (p "merc" "ncm" z-1 ncm-0) (p "merc" "item" z-1 item-0)
              (p "merc" "merc-conf" z-1 merc-conf-0)
              (p "merc" "mtr" z-1 mtr) (p "merc" "c" z-1 c)
              (p "merc" "m" z-1 m) (p "merc" "b" z-1 b)
              (prec z-0 0 z-1 0) (prec z-1 1 z 0) (uniq-at mtr z-1 1)
              (fact neq n-0 ncb) (fact neq n-0 ncm-0)
              (fact neq ncm-0 ncb)))))))
  (traces
    ((recv
       (enc n cost item merc-conf ncm bank-conf-commit
         (sign (order c m b cost for-bank) (privk "sig" c))
         (pubk "enc" m)))))
  (label 53)
  (unrealized (0 0))
  (maps
    ((0)
      ((for-bank for-bank) (bank-conf-commit bank-conf-commit)
        (cost cost) (n n) (ncm ncm) (item item) (merc-conf merc-conf)
        (c c) (m m) (b b))))
  (origs)
  (comment "1 in cohort - 1 not yet seen"))

(defskeleton minipay
  (vars (bank-conf-commit mesg) (account acct) (cost amount)
    (n ncm n-0 ncb ncm-0 data) (item item-0 merchandise)
    (merc-conf merc-conf-0 bank-conf text) (c m b name))
  (defstrand merc 1
    (for-bank
      (enc n-0 cost account bank-conf ncb
        (hash n-0 (hash ncm-0 item-0 merc-conf-0)) (pubk "enc" b)))
    (bank-conf-commit bank-conf-commit) (cost cost) (n n) (ncm ncm)
    (item item) (merc-conf merc-conf) (c c) (m m) (b b))
  (defstrand cust 1 (account account) (cost cost) (n n-0) (ncb ncb)
    (ncm ncm-0) (item item-0) (merc-conf merc-conf-0)
    (bank-conf bank-conf) (c c) (m m) (b b))
  (precedes ((1 0) (0 0)))
  (non-orig (privk "enc" m) (privk "sig" c))
  (facts (neq n-0 ncb) (neq n-0 ncm-0) (neq ncm-0 ncb))
  (goals
    (forall
      ((for-bank bank-conf-commit mesg) (cost amount) (n ncm data)
        (item merchandise) (merc-conf text) (c m b name) (z strd))
      (implies
        (and (p "merc" z 1) (p "merc" "for-bank" z for-bank)
          (p "merc" "bank-conf-commit" z bank-conf-commit)
          (p "merc" "cost" z cost) (p "merc" "n" z n)
          (p "merc" "ncm" z ncm) (p "merc" "item" z item)
          (p "merc" "merc-conf" z merc-conf) (p "merc" "c" z c)
          (p "merc" "m" z m) (p "merc" "b" z b) (non (privk "enc" m))
          (non (privk "sig" c)))
        (or
          (exists
            ((account acct) (ncb data) (bank-conf text) (z-0 strd))
            (and
              (= for-bank
                (enc n cost account bank-conf ncb
                  (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
              (= bank-conf-commit (hash n (hash ncb bank-conf)))
              (p "cust" z-0 1)
              (p "merc" "for-bank" z
                (enc n cost account bank-conf ncb
                  (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
              (p "merc" "bank-conf-commit" z
                (hash n (hash ncb bank-conf)))
              (p "cust" "account" z-0 account)
              (p "cust" "cost" z-0 cost) (p "cust" "n" z-0 n)
              (p "cust" "ncb" z-0 ncb) (p "cust" "ncm" z-0 ncm)
              (p "cust" "item" z-0 item)
              (p "cust" "merc-conf" z-0 merc-conf)
              (p "cust" "bank-conf" z-0 bank-conf) (p "cust" "c" z-0 c)
              (p "cust" "m" z-0 m) (p "cust" "b" z-0 b) (prec z-0 0 z 0)
              (fact neq n ncb) (fact neq n ncm) (fact neq ncm ncb)))
          (exists
            ((account acct) (n-0 ncb ncm-0 data) (item-0 merchandise)
              (merc-conf-0 bank-conf mtr text) (z-0 z-1 strd))
            (and
              (= for-bank
                (enc n-0 cost account bank-conf ncb
                  (hash n-0 (hash ncm-0 item-0 merc-conf-0))
                  (pubk "enc" b))) (p "cust" z-0 1) (p "merc" z-1 2)
              (p "merc" "for-bank" z
                (enc n-0 cost account bank-conf ncb
                  (hash n-0 (hash ncm-0 item-0 merc-conf-0))
                  (pubk "enc" b))) (p "cust" "account" z-0 account)
              (p "cust" "cost" z-0 cost) (p "cust" "n" z-0 n-0)
              (p "cust" "ncb" z-0 ncb) (p "cust" "ncm" z-0 ncm-0)
              (p "cust" "item" z-0 item-0)
              (p "cust" "merc-conf" z-0 merc-conf-0)
              (p "cust" "bank-conf" z-0 bank-conf) (p "cust" "c" z-0 c)
              (p "cust" "m" z-0 m) (p "cust" "b" z-0 b)
              (p "merc" "for-bank" z-1
                (enc n-0 cost account bank-conf ncb
                  (hash n-0 (hash ncm-0 item-0 merc-conf-0))
                  (pubk "enc" b)))
              (p "merc" "bank-conf-commit" z-1
                (hash n-0 (hash ncb bank-conf)))
              (p "merc" "cost" z-1 cost) (p "merc" "n" z-1 n-0)
              (p "merc" "ncm" z-1 ncm-0) (p "merc" "item" z-1 item-0)
              (p "merc" "merc-conf" z-1 merc-conf-0)
              (p "merc" "mtr" z-1 mtr) (p "merc" "c" z-1 c)
              (p "merc" "m" z-1 m) (p "merc" "b" z-1 b)
              (prec z-0 0 z-1 0) (prec z-1 1 z 0) (uniq-at mtr z-1 1)
              (fact neq n-0 ncb) (fact neq n-0 ncm-0)
              (fact neq ncm-0 ncb)))))))
  (rule fact-cust-neq0 fact-cust-neq1 fact-cust-neq2)
  (operation encryption-test (added-strand cust 1)
    (sign
      (order c m b cost
        (enc n-0 cost account bank-conf ncb
          (hash n-0 (hash ncm-0 item-0 merc-conf-0)) (pubk "enc" b)))
      (privk "sig" c)) (0 0))
  (strand-map 0)
  (traces
    ((recv
       (enc n cost item merc-conf ncm bank-conf-commit
         (sign
           (order c m b cost
             (enc n-0 cost account bank-conf ncb
               (hash n-0 (hash ncm-0 item-0 merc-conf-0))
               (pubk "enc" b))) (privk "sig" c)) (pubk "enc" m))))
    ((send
       (enc n-0 cost item-0 merc-conf-0 ncm-0
         (hash n-0 (hash ncb bank-conf))
         (sign
           (order c m b cost
             (enc n-0 cost account bank-conf ncb
               (hash n-0 (hash ncm-0 item-0 merc-conf-0))
               (pubk "enc" b))) (privk "sig" c)) (pubk "enc" m)))))
  (label 54)
  (parent 53)
  (unrealized (0 0))
  (maps
    ((0)
      ((for-bank
         (enc n-0 cost account bank-conf ncb
           (hash n-0 (hash ncm-0 item-0 merc-conf-0)) (pubk "enc" b)))
        (bank-conf-commit bank-conf-commit) (cost cost) (n n) (ncm ncm)
        (item item) (merc-conf merc-conf) (c c) (m m) (b b))))
  (comment "2 in cohort - 2 not yet seen"))

(defskeleton minipay
  (vars (account acct) (cost amount) (n ncb ncm data) (item merchandise)
    (merc-conf bank-conf text) (c m b name))
  (defstrand merc 1
    (for-bank
      (enc n cost account bank-conf ncb
        (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
    (bank-conf-commit (hash n (hash ncb bank-conf))) (cost cost) (n n)
    (ncm ncm) (item item) (merc-conf merc-conf) (c c) (m m) (b b))
  (defstrand cust 1 (account account) (cost cost) (n n) (ncb ncb)
    (ncm ncm) (item item) (merc-conf merc-conf) (bank-conf bank-conf)
    (c c) (m m) (b b))
  (precedes ((1 0) (0 0)))
  (non-orig (privk "enc" m) (privk "sig" c))
  (facts (neq n ncb) (neq n ncm) (neq ncm ncb))
  (goals
    (forall
      ((for-bank bank-conf-commit mesg) (cost amount) (n ncm data)
        (item merchandise) (merc-conf text) (c m b name) (z strd))
      (implies
        (and (p "merc" z 1) (p "merc" "for-bank" z for-bank)
          (p "merc" "bank-conf-commit" z bank-conf-commit)
          (p "merc" "cost" z cost) (p "merc" "n" z n)
          (p "merc" "ncm" z ncm) (p "merc" "item" z item)
          (p "merc" "merc-conf" z merc-conf) (p "merc" "c" z c)
          (p "merc" "m" z m) (p "merc" "b" z b) (non (privk "enc" m))
          (non (privk "sig" c)))
        (or
          (exists
            ((account acct) (ncb data) (bank-conf text) (z-0 strd))
            (and
              (= for-bank
                (enc n cost account bank-conf ncb
                  (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
              (= bank-conf-commit (hash n (hash ncb bank-conf)))
              (p "cust" z-0 1)
              (p "merc" "for-bank" z
                (enc n cost account bank-conf ncb
                  (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
              (p "merc" "bank-conf-commit" z
                (hash n (hash ncb bank-conf)))
              (p "cust" "account" z-0 account)
              (p "cust" "cost" z-0 cost) (p "cust" "n" z-0 n)
              (p "cust" "ncb" z-0 ncb) (p "cust" "ncm" z-0 ncm)
              (p "cust" "item" z-0 item)
              (p "cust" "merc-conf" z-0 merc-conf)
              (p "cust" "bank-conf" z-0 bank-conf) (p "cust" "c" z-0 c)
              (p "cust" "m" z-0 m) (p "cust" "b" z-0 b) (prec z-0 0 z 0)
              (fact neq n ncb) (fact neq n ncm) (fact neq ncm ncb)))
          (exists
            ((account acct) (n-0 ncb ncm-0 data) (item-0 merchandise)
              (merc-conf-0 bank-conf mtr text) (z-0 z-1 strd))
            (and
              (= for-bank
                (enc n-0 cost account bank-conf ncb
                  (hash n-0 (hash ncm-0 item-0 merc-conf-0))
                  (pubk "enc" b))) (p "cust" z-0 1) (p "merc" z-1 2)
              (p "merc" "for-bank" z
                (enc n-0 cost account bank-conf ncb
                  (hash n-0 (hash ncm-0 item-0 merc-conf-0))
                  (pubk "enc" b))) (p "cust" "account" z-0 account)
              (p "cust" "cost" z-0 cost) (p "cust" "n" z-0 n-0)
              (p "cust" "ncb" z-0 ncb) (p "cust" "ncm" z-0 ncm-0)
              (p "cust" "item" z-0 item-0)
              (p "cust" "merc-conf" z-0 merc-conf-0)
              (p "cust" "bank-conf" z-0 bank-conf) (p "cust" "c" z-0 c)
              (p "cust" "m" z-0 m) (p "cust" "b" z-0 b)
              (p "merc" "for-bank" z-1
                (enc n-0 cost account bank-conf ncb
                  (hash n-0 (hash ncm-0 item-0 merc-conf-0))
                  (pubk "enc" b)))
              (p "merc" "bank-conf-commit" z-1
                (hash n-0 (hash ncb bank-conf)))
              (p "merc" "cost" z-1 cost) (p "merc" "n" z-1 n-0)
              (p "merc" "ncm" z-1 ncm-0) (p "merc" "item" z-1 item-0)
              (p "merc" "merc-conf" z-1 merc-conf-0)
              (p "merc" "mtr" z-1 mtr) (p "merc" "c" z-1 c)
              (p "merc" "m" z-1 m) (p "merc" "b" z-1 b)
              (prec z-0 0 z-1 0) (prec z-1 1 z 0) (uniq-at mtr z-1 1)
              (fact neq n-0 ncb) (fact neq n-0 ncm-0)
              (fact neq ncm-0 ncb)))))))
  (operation encryption-test
    (contracted (bank-conf-commit (hash n (hash ncb bank-conf))) (n-0 n)
      (ncm-0 ncm) (item-0 item) (merc-conf-0 merc-conf))
    (sign
      (order c m b cost
        (enc n cost account bank-conf ncb
          (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
      (privk "sig" c)) (0 0)
    (enc n cost item merc-conf ncm (hash n (hash ncb bank-conf))
      (sign
        (order c m b cost
          (enc n cost account bank-conf ncb
            (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
        (privk "sig" c)) (pubk "enc" m)))
  (strand-map 0 1)
  (traces
    ((recv
       (enc n cost item merc-conf ncm (hash n (hash ncb bank-conf))
         (sign
           (order c m b cost
             (enc n cost account bank-conf ncb
               (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
           (privk "sig" c)) (pubk "enc" m))))
    ((send
       (enc n cost item merc-conf ncm (hash n (hash ncb bank-conf))
         (sign
           (order c m b cost
             (enc n cost account bank-conf ncb
               (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
           (privk "sig" c)) (pubk "enc" m)))))
  (label 55)
  (parent 54)
  (realized)
  (shape)
  (satisfies yes)
  (maps
    ((0)
      ((for-bank
         (enc n cost account bank-conf ncb
           (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
        (bank-conf-commit (hash n (hash ncb bank-conf))) (cost cost)
        (n n) (ncm ncm) (item item) (merc-conf merc-conf) (c c) (m m)
        (b b))))
  (origs))

(defskeleton minipay
  (vars (bank-conf-commit mesg) (account acct) (cost amount)
    (n ncm n-0 ncb ncm-0 data) (item item-0 merchandise)
    (merc-conf merc-conf-0 bank-conf mtr text) (c m b name))
  (defstrand merc 1
    (for-bank
      (enc n-0 cost account bank-conf ncb
        (hash n-0 (hash ncm-0 item-0 merc-conf-0)) (pubk "enc" b)))
    (bank-conf-commit bank-conf-commit) (cost cost) (n n) (ncm ncm)
    (item item) (merc-conf merc-conf) (c c) (m m) (b b))
  (defstrand cust 1 (account account) (cost cost) (n n-0) (ncb ncb)
    (ncm ncm-0) (item item-0) (merc-conf merc-conf-0)
    (bank-conf bank-conf) (c c) (m m) (b b))
  (defstrand merc 2
    (for-bank
      (enc n-0 cost account bank-conf ncb
        (hash n-0 (hash ncm-0 item-0 merc-conf-0)) (pubk "enc" b)))
    (bank-conf-commit (hash n-0 (hash ncb bank-conf))) (cost cost)
    (n n-0) (ncm ncm-0) (item item-0) (merc-conf merc-conf-0) (mtr mtr)
    (c c) (m m) (b b))
  (precedes ((1 0) (0 0)) ((2 1) (0 0)))
  (non-orig (privk "enc" m) (privk "sig" c))
  (uniq-orig mtr)
  (facts (neq n-0 ncb) (neq n-0 ncm-0) (neq ncm-0 ncb))
  (goals
    (forall
      ((for-bank bank-conf-commit mesg) (cost amount) (n ncm data)
        (item merchandise) (merc-conf text) (c m b name) (z strd))
      (implies
        (and (p "merc" z 1) (p "merc" "for-bank" z for-bank)
          (p "merc" "bank-conf-commit" z bank-conf-commit)
          (p "merc" "cost" z cost) (p "merc" "n" z n)
          (p "merc" "ncm" z ncm) (p "merc" "item" z item)
          (p "merc" "merc-conf" z merc-conf) (p "merc" "c" z c)
          (p "merc" "m" z m) (p "merc" "b" z b) (non (privk "enc" m))
          (non (privk "sig" c)))
        (or
          (exists
            ((account acct) (ncb data) (bank-conf text) (z-0 strd))
            (and
              (= for-bank
                (enc n cost account bank-conf ncb
                  (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
              (= bank-conf-commit (hash n (hash ncb bank-conf)))
              (p "cust" z-0 1)
              (p "merc" "for-bank" z
                (enc n cost account bank-conf ncb
                  (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
              (p "merc" "bank-conf-commit" z
                (hash n (hash ncb bank-conf)))
              (p "cust" "account" z-0 account)
              (p "cust" "cost" z-0 cost) (p "cust" "n" z-0 n)
              (p "cust" "ncb" z-0 ncb) (p "cust" "ncm" z-0 ncm)
              (p "cust" "item" z-0 item)
              (p "cust" "merc-conf" z-0 merc-conf)
              (p "cust" "bank-conf" z-0 bank-conf) (p "cust" "c" z-0 c)
              (p "cust" "m" z-0 m) (p "cust" "b" z-0 b) (prec z-0 0 z 0)
              (fact neq n ncb) (fact neq n ncm) (fact neq ncm ncb)))
          (exists
            ((account acct) (n-0 ncb ncm-0 data) (item-0 merchandise)
              (merc-conf-0 bank-conf mtr text) (z-0 z-1 strd))
            (and
              (= for-bank
                (enc n-0 cost account bank-conf ncb
                  (hash n-0 (hash ncm-0 item-0 merc-conf-0))
                  (pubk "enc" b))) (p "cust" z-0 1) (p "merc" z-1 2)
              (p "merc" "for-bank" z
                (enc n-0 cost account bank-conf ncb
                  (hash n-0 (hash ncm-0 item-0 merc-conf-0))
                  (pubk "enc" b))) (p "cust" "account" z-0 account)
              (p "cust" "cost" z-0 cost) (p "cust" "n" z-0 n-0)
              (p "cust" "ncb" z-0 ncb) (p "cust" "ncm" z-0 ncm-0)
              (p "cust" "item" z-0 item-0)
              (p "cust" "merc-conf" z-0 merc-conf-0)
              (p "cust" "bank-conf" z-0 bank-conf) (p "cust" "c" z-0 c)
              (p "cust" "m" z-0 m) (p "cust" "b" z-0 b)
              (p "merc" "for-bank" z-1
                (enc n-0 cost account bank-conf ncb
                  (hash n-0 (hash ncm-0 item-0 merc-conf-0))
                  (pubk "enc" b)))
              (p "merc" "bank-conf-commit" z-1
                (hash n-0 (hash ncb bank-conf)))
              (p "merc" "cost" z-1 cost) (p "merc" "n" z-1 n-0)
              (p "merc" "ncm" z-1 ncm-0) (p "merc" "item" z-1 item-0)
              (p "merc" "merc-conf" z-1 merc-conf-0)
              (p "merc" "mtr" z-1 mtr) (p "merc" "c" z-1 c)
              (p "merc" "m" z-1 m) (p "merc" "b" z-1 b)
              (prec z-0 0 z-1 0) (prec z-1 1 z 0) (uniq-at mtr z-1 1)
              (fact neq n-0 ncb) (fact neq n-0 ncm-0)
              (fact neq ncm-0 ncb)))))))
  (operation encryption-test (added-strand merc 2)
    (sign
      (order c m b cost
        (enc n-0 cost account bank-conf ncb
          (hash n-0 (hash ncm-0 item-0 merc-conf-0)) (pubk "enc" b)))
      (privk "sig" c)) (0 0)
    (enc n-0 cost item-0 merc-conf-0 ncm-0
      (hash n-0 (hash ncb bank-conf))
      (sign
        (order c m b cost
          (enc n-0 cost account bank-conf ncb
            (hash n-0 (hash ncm-0 item-0 merc-conf-0)) (pubk "enc" b)))
        (privk "sig" c)) (pubk "enc" m)))
  (strand-map 0 1)
  (traces
    ((recv
       (enc n cost item merc-conf ncm bank-conf-commit
         (sign
           (order c m b cost
             (enc n-0 cost account bank-conf ncb
               (hash n-0 (hash ncm-0 item-0 merc-conf-0))
               (pubk "enc" b))) (privk "sig" c)) (pubk "enc" m))))
    ((send
       (enc n-0 cost item-0 merc-conf-0 ncm-0
         (hash n-0 (hash ncb bank-conf))
         (sign
           (order c m b cost
             (enc n-0 cost account bank-conf ncb
               (hash n-0 (hash ncm-0 item-0 merc-conf-0))
               (pubk "enc" b))) (privk "sig" c)) (pubk "enc" m))))
    ((recv
       (enc n-0 cost item-0 merc-conf-0 ncm-0
         (hash n-0 (hash ncb bank-conf))
         (sign
           (order c m b cost
             (enc n-0 cost account bank-conf ncb
               (hash n-0 (hash ncm-0 item-0 merc-conf-0))
               (pubk "enc" b))) (privk "sig" c)) (pubk "enc" m)))
      (send
        (enc
          (payreq c m b (hash cost n-0) (hash ncm-0 item-0 merc-conf-0)
            mtr
            (cat
              (sign
                (order c m b cost
                  (enc n-0 cost account bank-conf ncb
                    (hash n-0 (hash ncm-0 item-0 merc-conf-0))
                    (pubk "enc" b))) (privk "sig" c))
              (enc n-0 cost account bank-conf ncb
                (hash n-0 (hash ncm-0 item-0 merc-conf-0))
                (pubk "enc" b)))) (pubk "enc" b)))))
  (label 56)
  (parent 54)
  (unrealized (2 0))
  (maps
    ((0)
      ((for-bank
         (enc n-0 cost account bank-conf ncb
           (hash n-0 (hash ncm-0 item-0 merc-conf-0)) (pubk "enc" b)))
        (bank-conf-commit bank-conf-commit) (cost cost) (n n) (ncm ncm)
        (item item) (merc-conf merc-conf) (c c) (m m) (b b))))
  (comment "2 in cohort - 2 not yet seen"))

(defskeleton minipay
  (vars (bank-conf-commit mesg) (account acct) (cost amount)
    (n ncm n-0 ncb ncm-0 data) (item item-0 merchandise)
    (merc-conf merc-conf-0 bank-conf mtr text) (c m b name))
  (defstrand merc 1
    (for-bank
      (enc n-0 cost account bank-conf ncb
        (hash n-0 (hash ncm-0 item-0 merc-conf-0)) (pubk "enc" b)))
    (bank-conf-commit bank-conf-commit) (cost cost) (n n) (ncm ncm)
    (item item) (merc-conf merc-conf) (c c) (m m) (b b))
  (defstrand cust 1 (account account) (cost cost) (n n-0) (ncb ncb)
    (ncm ncm-0) (item item-0) (merc-conf merc-conf-0)
    (bank-conf bank-conf) (c c) (m m) (b b))
  (defstrand merc 2
    (for-bank
      (enc n-0 cost account bank-conf ncb
        (hash n-0 (hash ncm-0 item-0 merc-conf-0)) (pubk "enc" b)))
    (bank-conf-commit (hash n-0 (hash ncb bank-conf))) (cost cost)
    (n n-0) (ncm ncm-0) (item item-0) (merc-conf merc-conf-0) (mtr mtr)
    (c c) (m m) (b b))
  (precedes ((1 0) (2 0)) ((2 1) (0 0)))
  (non-orig (privk "enc" m) (privk "sig" c))
  (uniq-orig mtr)
  (facts (neq n-0 ncb) (neq n-0 ncm-0) (neq ncm-0 ncb))
  (goals
    (forall
      ((for-bank bank-conf-commit mesg) (cost amount) (n ncm data)
        (item merchandise) (merc-conf text) (c m b name) (z strd))
      (implies
        (and (p "merc" z 1) (p "merc" "for-bank" z for-bank)
          (p "merc" "bank-conf-commit" z bank-conf-commit)
          (p "merc" "cost" z cost) (p "merc" "n" z n)
          (p "merc" "ncm" z ncm) (p "merc" "item" z item)
          (p "merc" "merc-conf" z merc-conf) (p "merc" "c" z c)
          (p "merc" "m" z m) (p "merc" "b" z b) (non (privk "enc" m))
          (non (privk "sig" c)))
        (or
          (exists
            ((account acct) (ncb data) (bank-conf text) (z-0 strd))
            (and
              (= for-bank
                (enc n cost account bank-conf ncb
                  (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
              (= bank-conf-commit (hash n (hash ncb bank-conf)))
              (p "cust" z-0 1)
              (p "merc" "for-bank" z
                (enc n cost account bank-conf ncb
                  (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
              (p "merc" "bank-conf-commit" z
                (hash n (hash ncb bank-conf)))
              (p "cust" "account" z-0 account)
              (p "cust" "cost" z-0 cost) (p "cust" "n" z-0 n)
              (p "cust" "ncb" z-0 ncb) (p "cust" "ncm" z-0 ncm)
              (p "cust" "item" z-0 item)
              (p "cust" "merc-conf" z-0 merc-conf)
              (p "cust" "bank-conf" z-0 bank-conf) (p "cust" "c" z-0 c)
              (p "cust" "m" z-0 m) (p "cust" "b" z-0 b) (prec z-0 0 z 0)
              (fact neq n ncb) (fact neq n ncm) (fact neq ncm ncb)))
          (exists
            ((account acct) (n-0 ncb ncm-0 data) (item-0 merchandise)
              (merc-conf-0 bank-conf mtr text) (z-0 z-1 strd))
            (and
              (= for-bank
                (enc n-0 cost account bank-conf ncb
                  (hash n-0 (hash ncm-0 item-0 merc-conf-0))
                  (pubk "enc" b))) (p "cust" z-0 1) (p "merc" z-1 2)
              (p "merc" "for-bank" z
                (enc n-0 cost account bank-conf ncb
                  (hash n-0 (hash ncm-0 item-0 merc-conf-0))
                  (pubk "enc" b))) (p "cust" "account" z-0 account)
              (p "cust" "cost" z-0 cost) (p "cust" "n" z-0 n-0)
              (p "cust" "ncb" z-0 ncb) (p "cust" "ncm" z-0 ncm-0)
              (p "cust" "item" z-0 item-0)
              (p "cust" "merc-conf" z-0 merc-conf-0)
              (p "cust" "bank-conf" z-0 bank-conf) (p "cust" "c" z-0 c)
              (p "cust" "m" z-0 m) (p "cust" "b" z-0 b)
              (p "merc" "for-bank" z-1
                (enc n-0 cost account bank-conf ncb
                  (hash n-0 (hash ncm-0 item-0 merc-conf-0))
                  (pubk "enc" b)))
              (p "merc" "bank-conf-commit" z-1
                (hash n-0 (hash ncb bank-conf)))
              (p "merc" "cost" z-1 cost) (p "merc" "n" z-1 n-0)
              (p "merc" "ncm" z-1 ncm-0) (p "merc" "item" z-1 item-0)
              (p "merc" "merc-conf" z-1 merc-conf-0)
              (p "merc" "mtr" z-1 mtr) (p "merc" "c" z-1 c)
              (p "merc" "m" z-1 m) (p "merc" "b" z-1 b)
              (prec z-0 0 z-1 0) (prec z-1 1 z 0) (uniq-at mtr z-1 1)
              (fact neq n-0 ncb) (fact neq n-0 ncm-0)
              (fact neq ncm-0 ncb)))))))
  (operation encryption-test (displaced 3 1 cust 1)
    (sign
      (order c m b cost
        (enc n-0 cost account bank-conf ncb
          (hash n-0 (hash ncm-0 item-0 merc-conf-0)) (pubk "enc" b)))
      (privk "sig" c)) (2 0))
  (strand-map 0 1 2)
  (traces
    ((recv
       (enc n cost item merc-conf ncm bank-conf-commit
         (sign
           (order c m b cost
             (enc n-0 cost account bank-conf ncb
               (hash n-0 (hash ncm-0 item-0 merc-conf-0))
               (pubk "enc" b))) (privk "sig" c)) (pubk "enc" m))))
    ((send
       (enc n-0 cost item-0 merc-conf-0 ncm-0
         (hash n-0 (hash ncb bank-conf))
         (sign
           (order c m b cost
             (enc n-0 cost account bank-conf ncb
               (hash n-0 (hash ncm-0 item-0 merc-conf-0))
               (pubk "enc" b))) (privk "sig" c)) (pubk "enc" m))))
    ((recv
       (enc n-0 cost item-0 merc-conf-0 ncm-0
         (hash n-0 (hash ncb bank-conf))
         (sign
           (order c m b cost
             (enc n-0 cost account bank-conf ncb
               (hash n-0 (hash ncm-0 item-0 merc-conf-0))
               (pubk "enc" b))) (privk "sig" c)) (pubk "enc" m)))
      (send
        (enc
          (payreq c m b (hash cost n-0) (hash ncm-0 item-0 merc-conf-0)
            mtr
            (cat
              (sign
                (order c m b cost
                  (enc n-0 cost account bank-conf ncb
                    (hash n-0 (hash ncm-0 item-0 merc-conf-0))
                    (pubk "enc" b))) (privk "sig" c))
              (enc n-0 cost account bank-conf ncb
                (hash n-0 (hash ncm-0 item-0 merc-conf-0))
                (pubk "enc" b)))) (pubk "enc" b)))))
  (label 57)
  (parent 56)
  (realized)
  (shape)
  (satisfies yes)
  (maps
    ((0)
      ((for-bank
         (enc n-0 cost account bank-conf ncb
           (hash n-0 (hash ncm-0 item-0 merc-conf-0)) (pubk "enc" b)))
        (bank-conf-commit bank-conf-commit) (cost cost) (n n) (ncm ncm)
        (item item) (merc-conf merc-conf) (c c) (m m) (b b))))
  (origs (mtr (2 1))))

(defskeleton minipay
  (vars (bank-conf-commit mesg) (account acct) (cost amount)
    (n ncm n-0 ncb ncm-0 data) (item item-0 merchandise)
    (merc-conf merc-conf-0 bank-conf mtr text) (c m b name))
  (defstrand merc 1
    (for-bank
      (enc n-0 cost account bank-conf ncb
        (hash n-0 (hash ncm-0 item-0 merc-conf-0)) (pubk "enc" b)))
    (bank-conf-commit bank-conf-commit) (cost cost) (n n) (ncm ncm)
    (item item) (merc-conf merc-conf) (c c) (m m) (b b))
  (defstrand cust 1 (account account) (cost cost) (n n-0) (ncb ncb)
    (ncm ncm-0) (item item-0) (merc-conf merc-conf-0)
    (bank-conf bank-conf) (c c) (m m) (b b))
  (defstrand merc 2
    (for-bank
      (enc n-0 cost account bank-conf ncb
        (hash n-0 (hash ncm-0 item-0 merc-conf-0)) (pubk "enc" b)))
    (bank-conf-commit (hash n-0 (hash ncb bank-conf))) (cost cost)
    (n n-0) (ncm ncm-0) (item item-0) (merc-conf merc-conf-0) (mtr mtr)
    (c c) (m m) (b b))
  (defstrand cust 1 (account account) (cost cost) (n n-0) (ncb ncb)
    (ncm ncm-0) (item item-0) (merc-conf merc-conf-0)
    (bank-conf bank-conf) (c c) (m m) (b b))
  (precedes ((1 0) (0 0)) ((2 1) (0 0)) ((3 0) (2 0)))
  (non-orig (privk "enc" m) (privk "sig" c))
  (uniq-orig mtr)
  (facts (neq n-0 ncb) (neq n-0 ncm-0) (neq ncm-0 ncb))
  (goals
    (forall
      ((for-bank bank-conf-commit mesg) (cost amount) (n ncm data)
        (item merchandise) (merc-conf text) (c m b name) (z strd))
      (implies
        (and (p "merc" z 1) (p "merc" "for-bank" z for-bank)
          (p "merc" "bank-conf-commit" z bank-conf-commit)
          (p "merc" "cost" z cost) (p "merc" "n" z n)
          (p "merc" "ncm" z ncm) (p "merc" "item" z item)
          (p "merc" "merc-conf" z merc-conf) (p "merc" "c" z c)
          (p "merc" "m" z m) (p "merc" "b" z b) (non (privk "enc" m))
          (non (privk "sig" c)))
        (or
          (exists
            ((account acct) (ncb data) (bank-conf text) (z-0 strd))
            (and
              (= for-bank
                (enc n cost account bank-conf ncb
                  (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
              (= bank-conf-commit (hash n (hash ncb bank-conf)))
              (p "cust" z-0 1)
              (p "merc" "for-bank" z
                (enc n cost account bank-conf ncb
                  (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
              (p "merc" "bank-conf-commit" z
                (hash n (hash ncb bank-conf)))
              (p "cust" "account" z-0 account)
              (p "cust" "cost" z-0 cost) (p "cust" "n" z-0 n)
              (p "cust" "ncb" z-0 ncb) (p "cust" "ncm" z-0 ncm)
              (p "cust" "item" z-0 item)
              (p "cust" "merc-conf" z-0 merc-conf)
              (p "cust" "bank-conf" z-0 bank-conf) (p "cust" "c" z-0 c)
              (p "cust" "m" z-0 m) (p "cust" "b" z-0 b) (prec z-0 0 z 0)
              (fact neq n ncb) (fact neq n ncm) (fact neq ncm ncb)))
          (exists
            ((account acct) (n-0 ncb ncm-0 data) (item-0 merchandise)
              (merc-conf-0 bank-conf mtr text) (z-0 z-1 strd))
            (and
              (= for-bank
                (enc n-0 cost account bank-conf ncb
                  (hash n-0 (hash ncm-0 item-0 merc-conf-0))
                  (pubk "enc" b))) (p "cust" z-0 1) (p "merc" z-1 2)
              (p "merc" "for-bank" z
                (enc n-0 cost account bank-conf ncb
                  (hash n-0 (hash ncm-0 item-0 merc-conf-0))
                  (pubk "enc" b))) (p "cust" "account" z-0 account)
              (p "cust" "cost" z-0 cost) (p "cust" "n" z-0 n-0)
              (p "cust" "ncb" z-0 ncb) (p "cust" "ncm" z-0 ncm-0)
              (p "cust" "item" z-0 item-0)
              (p "cust" "merc-conf" z-0 merc-conf-0)
              (p "cust" "bank-conf" z-0 bank-conf) (p "cust" "c" z-0 c)
              (p "cust" "m" z-0 m) (p "cust" "b" z-0 b)
              (p "merc" "for-bank" z-1
                (enc n-0 cost account bank-conf ncb
                  (hash n-0 (hash ncm-0 item-0 merc-conf-0))
                  (pubk "enc" b)))
              (p "merc" "bank-conf-commit" z-1
                (hash n-0 (hash ncb bank-conf)))
              (p "merc" "cost" z-1 cost) (p "merc" "n" z-1 n-0)
              (p "merc" "ncm" z-1 ncm-0) (p "merc" "item" z-1 item-0)
              (p "merc" "merc-conf" z-1 merc-conf-0)
              (p "merc" "mtr" z-1 mtr) (p "merc" "c" z-1 c)
              (p "merc" "m" z-1 m) (p "merc" "b" z-1 b)
              (prec z-0 0 z-1 0) (prec z-1 1 z 0) (uniq-at mtr z-1 1)
              (fact neq n-0 ncb) (fact neq n-0 ncm-0)
              (fact neq ncm-0 ncb)))))))
  (operation encryption-test (added-strand cust 1)
    (sign
      (order c m b cost
        (enc n-0 cost account bank-conf ncb
          (hash n-0 (hash ncm-0 item-0 merc-conf-0)) (pubk "enc" b)))
      (privk "sig" c)) (2 0))
  (strand-map 0 1 2)
  (traces
    ((recv
       (enc n cost item merc-conf ncm bank-conf-commit
         (sign
           (order c m b cost
             (enc n-0 cost account bank-conf ncb
               (hash n-0 (hash ncm-0 item-0 merc-conf-0))
               (pubk "enc" b))) (privk "sig" c)) (pubk "enc" m))))
    ((send
       (enc n-0 cost item-0 merc-conf-0 ncm-0
         (hash n-0 (hash ncb bank-conf))
         (sign
           (order c m b cost
             (enc n-0 cost account bank-conf ncb
               (hash n-0 (hash ncm-0 item-0 merc-conf-0))
               (pubk "enc" b))) (privk "sig" c)) (pubk "enc" m))))
    ((recv
       (enc n-0 cost item-0 merc-conf-0 ncm-0
         (hash n-0 (hash ncb bank-conf))
         (sign
           (order c m b cost
             (enc n-0 cost account bank-conf ncb
               (hash n-0 (hash ncm-0 item-0 merc-conf-0))
               (pubk "enc" b))) (privk "sig" c)) (pubk "enc" m)))
      (send
        (enc
          (payreq c m b (hash cost n-0) (hash ncm-0 item-0 merc-conf-0)
            mtr
            (cat
              (sign
                (order c m b cost
                  (enc n-0 cost account bank-conf ncb
                    (hash n-0 (hash ncm-0 item-0 merc-conf-0))
                    (pubk "enc" b))) (privk "sig" c))
              (enc n-0 cost account bank-conf ncb
                (hash n-0 (hash ncm-0 item-0 merc-conf-0))
                (pubk "enc" b)))) (pubk "enc" b))))
    ((send
       (enc n-0 cost item-0 merc-conf-0 ncm-0
         (hash n-0 (hash ncb bank-conf))
         (sign
           (order c m b cost
             (enc n-0 cost account bank-conf ncb
               (hash n-0 (hash ncm-0 item-0 merc-conf-0))
               (pubk "enc" b))) (privk "sig" c)) (pubk "enc" m)))))
  (label 58)
  (parent 56)
  (realized)
  (seen 57)
  (seen-ops (57 (homomorphism-check 0 3 2)))
  (satisfies yes)
  (maps
    ((0)
      ((for-bank
         (enc n-0 cost account bank-conf ncb
           (hash n-0 (hash ncm-0 item-0 merc-conf-0)) (pubk "enc" b)))
        (bank-conf-commit bank-conf-commit) (cost cost) (n n) (ncm ncm)
        (item item) (merc-conf merc-conf) (c c) (m m) (b b))))
  (origs (mtr (2 1))))

(comment "Nothing left to do")

(defprotocol minipay basic
  (defrole cust
    (vars (c m b name) (cost amount) (item merchandise)
      (merc-conf bank-conf btr mtr text) (account acct)
      (n ncb ncm data))
    (trace
      (send
        (enc n cost item merc-conf ncm (hash n (hash ncb bank-conf))
          (sign
            (order c m b cost
              (enc n cost account bank-conf ncb
                (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
            (privk "sig" c)) (pubk "enc" m)))
      (recv
        (sign
          (bconf (hash c m b n cost (hash n (hash ncm item merc-conf)))
            btr mtr) (privk "sig" b)))
      (recv
        (sign
          (mconf (hash c m b n item cost (hash n (hash ncb bank-conf)))
            btr mtr) (privk "sig" m))))
    (facts (neq n ncb) (neq n ncm) (neq ncm ncb)))
  (defrole merc
    (vars (c m b name) (cost amount) (item merchandise)
      (merc-conf btr mtr text) (n ncm data)
      (for-bank bank-conf-commit bank-conf-decommit mesg))
    (trace
      (recv
        (enc n cost item merc-conf ncm bank-conf-commit
          (sign (order c m b cost for-bank) (privk "sig" c))
          (pubk "enc" m)))
      (send
        (enc
          (payreq c m b (hash cost n) (hash ncm item merc-conf) mtr
            (cat (sign (order c m b cost for-bank) (privk "sig" c))
              for-bank)) (pubk "enc" b)))
      (recv
        (enc bank-conf-decommit
          (sign
            (bconf
              (hash c m b n cost (hash n (hash ncm item merc-conf))) btr
              mtr) (privk "sig" b)) (pubk "enc" m)))
      (send
        (sign
          (bconf (hash c m b n cost (hash n (hash ncm item merc-conf)))
            btr mtr) (privk "sig" b)))
      (send
        (sign
          (mconf (hash c m b n item cost (hash n bank-conf-decommit))
            btr mtr) (privk "sig" m))))
    (uniq-orig mtr))
  (defrole bank
    (vars (c m b name) (cost amount) (bank-conf btr mtr text)
      (merc-conf-decommit mesg) (account acct) (n ncb data))
    (trace
      (recv
        (enc
          (payreq c m b (hash cost n) merc-conf-decommit mtr
            (cat
              (sign
                (order c m b cost
                  (enc n cost account bank-conf ncb
                    (hash n merc-conf-decommit) (pubk "enc" b)))
                (privk "sig" c))
              (enc n cost account bank-conf ncb
                (hash n merc-conf-decommit) (pubk "enc" b))))
          (pubk "enc" b)))
      (send
        (enc (hash ncb bank-conf)
          (sign
            (bconf (hash c m b n cost (hash n merc-conf-decommit)) btr
              mtr) (privk "sig" b)) (pubk "enc" m))))
    (uniq-orig btr))
  (defrule cheq-merc-4
    (forall
      ((z strd) (n data) (bank-conf-decommit bank-conf-commit mesg))
      (implies
        (and (p "merc" z (idx 4)) (p "merc" "n" z n)
          (p "merc" "bank-conf-decommit" z bank-conf-decommit)
          (p "merc" "bank-conf-commit" z bank-conf-commit))
        (= bank-conf-commit (hash n bank-conf-decommit)))))
  (defgenrule neqRl_indx
    (forall ((x indx)) (implies (fact neq x x) (false))))
  (defgenrule neqRl_strd
    (forall ((x strd)) (implies (fact neq x x) (false))))
  (defgenrule neqRl_mesg
    (forall ((x mesg)) (implies (fact neq x x) (false))))
  (defgenrule fact-cust-neq2
    (forall ((z strd) (ncb n data))
      (implies
        (and (p "cust" z (idx 1)) (p "cust" "n" z n)
          (p "cust" "ncb" z ncb)) (fact neq n ncb))))
  (defgenrule fact-cust-neq1
    (forall ((z strd) (ncm n data))
      (implies
        (and (p "cust" z (idx 1)) (p "cust" "n" z n)
          (p "cust" "ncm" z ncm)) (fact neq n ncm))))
  (defgenrule fact-cust-neq0
    (forall ((z strd) (ncb ncm data))
      (implies
        (and (p "cust" z (idx 1)) (p "cust" "ncm" z ncm)
          (p "cust" "ncb" z ncb)) (fact neq ncm ncb))))
  (defgenrule neqRl_indx
    (forall ((x indx)) (implies (fact neq x x) (false))))
  (defgenrule neqRl_strd
    (forall ((x strd)) (implies (fact neq x x) (false))))
  (defgenrule neqRl_mesg
    (forall ((x mesg)) (implies (fact neq x x) (false))))
  (defgenrule fact-cust-neq2
    (forall ((z strd) (ncb n data))
      (implies
        (and (p "cust" z (idx 1)) (p "cust" "n" z n)
          (p "cust" "ncb" z ncb)) (fact neq n ncb))))
  (defgenrule fact-cust-neq1
    (forall ((z strd) (ncm n data))
      (implies
        (and (p "cust" z (idx 1)) (p "cust" "n" z n)
          (p "cust" "ncm" z ncm)) (fact neq n ncm))))
  (defgenrule fact-cust-neq0
    (forall ((z strd) (ncb ncm data))
      (implies
        (and (p "cust" z (idx 1)) (p "cust" "ncm" z ncm)
          (p "cust" "ncb" z ncb)) (fact neq ncm ncb))))
  (lang (acct atom) (amount atom) (merchandise atom) (sign sign)
    (order (tuple 5)) (bconf (tuple 3)) (mconf (tuple 3))
    (payreq (tuple 7))))

(defskeleton minipay
  (vars (for-bank bank-conf-commit mesg) (cost amount) (n ncm data)
    (item merchandise) (merc-conf text) (c m b name))
  (defstrand merc 1 (for-bank for-bank)
    (bank-conf-commit bank-conf-commit) (cost cost) (n n) (ncm ncm)
    (item item) (merc-conf merc-conf) (c c) (m m) (b b))
  (non-orig (privk "enc" m) (privk "enc" b) (privk "sig" c))
  (goals
    (forall
      ((for-bank bank-conf-commit mesg) (cost amount) (n ncm data)
        (item merchandise) (merc-conf text) (c m b name) (z strd))
      (implies
        (and (p "merc" z 1) (p "merc" "for-bank" z for-bank)
          (p "merc" "bank-conf-commit" z bank-conf-commit)
          (p "merc" "cost" z cost) (p "merc" "n" z n)
          (p "merc" "ncm" z ncm) (p "merc" "item" z item)
          (p "merc" "merc-conf" z merc-conf) (p "merc" "c" z c)
          (p "merc" "m" z m) (p "merc" "b" z b) (non (privk "enc" m))
          (non (privk "enc" b)) (non (privk "sig" c)))
        (exists ((account acct) (ncb data) (bank-conf text) (z-0 strd))
          (and
            (= for-bank
              (enc n cost account bank-conf ncb
                (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
            (= bank-conf-commit (hash n (hash ncb bank-conf)))
            (p "cust" z-0 1)
            (p "merc" "for-bank" z
              (enc n cost account bank-conf ncb
                (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
            (p "merc" "bank-conf-commit" z
              (hash n (hash ncb bank-conf)))
            (p "cust" "account" z-0 account) (p "cust" "cost" z-0 cost)
            (p "cust" "n" z-0 n) (p "cust" "ncb" z-0 ncb)
            (p "cust" "ncm" z-0 ncm) (p "cust" "item" z-0 item)
            (p "cust" "merc-conf" z-0 merc-conf)
            (p "cust" "bank-conf" z-0 bank-conf) (p "cust" "c" z-0 c)
            (p "cust" "m" z-0 m) (p "cust" "b" z-0 b) (prec z-0 0 z 0)
            (fact neq n ncb) (fact neq n ncm) (fact neq ncm ncb))))))
  (traces
    ((recv
       (enc n cost item merc-conf ncm bank-conf-commit
         (sign (order c m b cost for-bank) (privk "sig" c))
         (pubk "enc" m)))))
  (label 59)
  (unrealized (0 0))
  (maps
    ((0)
      ((for-bank for-bank) (bank-conf-commit bank-conf-commit)
        (cost cost) (n n) (ncm ncm) (item item) (merc-conf merc-conf)
        (c c) (m m) (b b))))
  (origs)
  (comment "1 in cohort - 1 not yet seen"))

(defskeleton minipay
  (vars (bank-conf-commit mesg) (account acct) (cost amount)
    (n ncm n-0 ncb ncm-0 data) (item item-0 merchandise)
    (merc-conf merc-conf-0 bank-conf text) (c m b name))
  (defstrand merc 1
    (for-bank
      (enc n-0 cost account bank-conf ncb
        (hash n-0 (hash ncm-0 item-0 merc-conf-0)) (pubk "enc" b)))
    (bank-conf-commit bank-conf-commit) (cost cost) (n n) (ncm ncm)
    (item item) (merc-conf merc-conf) (c c) (m m) (b b))
  (defstrand cust 1 (account account) (cost cost) (n n-0) (ncb ncb)
    (ncm ncm-0) (item item-0) (merc-conf merc-conf-0)
    (bank-conf bank-conf) (c c) (m m) (b b))
  (precedes ((1 0) (0 0)))
  (non-orig (privk "enc" m) (privk "enc" b) (privk "sig" c))
  (facts (neq n-0 ncb) (neq n-0 ncm-0) (neq ncm-0 ncb))
  (goals
    (forall
      ((for-bank bank-conf-commit mesg) (cost amount) (n ncm data)
        (item merchandise) (merc-conf text) (c m b name) (z strd))
      (implies
        (and (p "merc" z 1) (p "merc" "for-bank" z for-bank)
          (p "merc" "bank-conf-commit" z bank-conf-commit)
          (p "merc" "cost" z cost) (p "merc" "n" z n)
          (p "merc" "ncm" z ncm) (p "merc" "item" z item)
          (p "merc" "merc-conf" z merc-conf) (p "merc" "c" z c)
          (p "merc" "m" z m) (p "merc" "b" z b) (non (privk "enc" m))
          (non (privk "enc" b)) (non (privk "sig" c)))
        (exists ((account acct) (ncb data) (bank-conf text) (z-0 strd))
          (and
            (= for-bank
              (enc n cost account bank-conf ncb
                (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
            (= bank-conf-commit (hash n (hash ncb bank-conf)))
            (p "cust" z-0 1)
            (p "merc" "for-bank" z
              (enc n cost account bank-conf ncb
                (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
            (p "merc" "bank-conf-commit" z
              (hash n (hash ncb bank-conf)))
            (p "cust" "account" z-0 account) (p "cust" "cost" z-0 cost)
            (p "cust" "n" z-0 n) (p "cust" "ncb" z-0 ncb)
            (p "cust" "ncm" z-0 ncm) (p "cust" "item" z-0 item)
            (p "cust" "merc-conf" z-0 merc-conf)
            (p "cust" "bank-conf" z-0 bank-conf) (p "cust" "c" z-0 c)
            (p "cust" "m" z-0 m) (p "cust" "b" z-0 b) (prec z-0 0 z 0)
            (fact neq n ncb) (fact neq n ncm) (fact neq ncm ncb))))))
  (rule fact-cust-neq0 fact-cust-neq1 fact-cust-neq2)
  (operation encryption-test (added-strand cust 1)
    (sign
      (order c m b cost
        (enc n-0 cost account bank-conf ncb
          (hash n-0 (hash ncm-0 item-0 merc-conf-0)) (pubk "enc" b)))
      (privk "sig" c)) (0 0))
  (strand-map 0)
  (traces
    ((recv
       (enc n cost item merc-conf ncm bank-conf-commit
         (sign
           (order c m b cost
             (enc n-0 cost account bank-conf ncb
               (hash n-0 (hash ncm-0 item-0 merc-conf-0))
               (pubk "enc" b))) (privk "sig" c)) (pubk "enc" m))))
    ((send
       (enc n-0 cost item-0 merc-conf-0 ncm-0
         (hash n-0 (hash ncb bank-conf))
         (sign
           (order c m b cost
             (enc n-0 cost account bank-conf ncb
               (hash n-0 (hash ncm-0 item-0 merc-conf-0))
               (pubk "enc" b))) (privk "sig" c)) (pubk "enc" m)))))
  (label 60)
  (parent 59)
  (unrealized (0 0))
  (maps
    ((0)
      ((for-bank
         (enc n-0 cost account bank-conf ncb
           (hash n-0 (hash ncm-0 item-0 merc-conf-0)) (pubk "enc" b)))
        (bank-conf-commit bank-conf-commit) (cost cost) (n n) (ncm ncm)
        (item item) (merc-conf merc-conf) (c c) (m m) (b b))))
  (comment "2 in cohort - 2 not yet seen"))

(defskeleton minipay
  (vars (account acct) (cost amount) (n ncb ncm data) (item merchandise)
    (merc-conf bank-conf text) (c m b name))
  (defstrand merc 1
    (for-bank
      (enc n cost account bank-conf ncb
        (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
    (bank-conf-commit (hash n (hash ncb bank-conf))) (cost cost) (n n)
    (ncm ncm) (item item) (merc-conf merc-conf) (c c) (m m) (b b))
  (defstrand cust 1 (account account) (cost cost) (n n) (ncb ncb)
    (ncm ncm) (item item) (merc-conf merc-conf) (bank-conf bank-conf)
    (c c) (m m) (b b))
  (precedes ((1 0) (0 0)))
  (non-orig (privk "enc" m) (privk "enc" b) (privk "sig" c))
  (facts (neq n ncb) (neq n ncm) (neq ncm ncb))
  (goals
    (forall
      ((for-bank bank-conf-commit mesg) (cost amount) (n ncm data)
        (item merchandise) (merc-conf text) (c m b name) (z strd))
      (implies
        (and (p "merc" z 1) (p "merc" "for-bank" z for-bank)
          (p "merc" "bank-conf-commit" z bank-conf-commit)
          (p "merc" "cost" z cost) (p "merc" "n" z n)
          (p "merc" "ncm" z ncm) (p "merc" "item" z item)
          (p "merc" "merc-conf" z merc-conf) (p "merc" "c" z c)
          (p "merc" "m" z m) (p "merc" "b" z b) (non (privk "enc" m))
          (non (privk "enc" b)) (non (privk "sig" c)))
        (exists ((account acct) (ncb data) (bank-conf text) (z-0 strd))
          (and
            (= for-bank
              (enc n cost account bank-conf ncb
                (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
            (= bank-conf-commit (hash n (hash ncb bank-conf)))
            (p "cust" z-0 1)
            (p "merc" "for-bank" z
              (enc n cost account bank-conf ncb
                (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
            (p "merc" "bank-conf-commit" z
              (hash n (hash ncb bank-conf)))
            (p "cust" "account" z-0 account) (p "cust" "cost" z-0 cost)
            (p "cust" "n" z-0 n) (p "cust" "ncb" z-0 ncb)
            (p "cust" "ncm" z-0 ncm) (p "cust" "item" z-0 item)
            (p "cust" "merc-conf" z-0 merc-conf)
            (p "cust" "bank-conf" z-0 bank-conf) (p "cust" "c" z-0 c)
            (p "cust" "m" z-0 m) (p "cust" "b" z-0 b) (prec z-0 0 z 0)
            (fact neq n ncb) (fact neq n ncm) (fact neq ncm ncb))))))
  (operation encryption-test
    (contracted (bank-conf-commit (hash n (hash ncb bank-conf))) (n-0 n)
      (ncm-0 ncm) (item-0 item) (merc-conf-0 merc-conf))
    (sign
      (order c m b cost
        (enc n cost account bank-conf ncb
          (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
      (privk "sig" c)) (0 0)
    (enc n cost item merc-conf ncm (hash n (hash ncb bank-conf))
      (sign
        (order c m b cost
          (enc n cost account bank-conf ncb
            (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
        (privk "sig" c)) (pubk "enc" m)))
  (strand-map 0 1)
  (traces
    ((recv
       (enc n cost item merc-conf ncm (hash n (hash ncb bank-conf))
         (sign
           (order c m b cost
             (enc n cost account bank-conf ncb
               (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
           (privk "sig" c)) (pubk "enc" m))))
    ((send
       (enc n cost item merc-conf ncm (hash n (hash ncb bank-conf))
         (sign
           (order c m b cost
             (enc n cost account bank-conf ncb
               (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
           (privk "sig" c)) (pubk "enc" m)))))
  (label 61)
  (parent 60)
  (realized)
  (shape)
  (satisfies yes)
  (maps
    ((0)
      ((for-bank
         (enc n cost account bank-conf ncb
           (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
        (bank-conf-commit (hash n (hash ncb bank-conf))) (cost cost)
        (n n) (ncm ncm) (item item) (merc-conf merc-conf) (c c) (m m)
        (b b))))
  (origs))

(defskeleton minipay
  (vars (bank-conf-commit mesg) (account acct) (cost amount)
    (n ncm n-0 ncb ncm-0 data) (item item-0 merchandise)
    (merc-conf merc-conf-0 bank-conf mtr text) (c m b name))
  (defstrand merc 1
    (for-bank
      (enc n-0 cost account bank-conf ncb
        (hash n-0 (hash ncm-0 item-0 merc-conf-0)) (pubk "enc" b)))
    (bank-conf-commit bank-conf-commit) (cost cost) (n n) (ncm ncm)
    (item item) (merc-conf merc-conf) (c c) (m m) (b b))
  (defstrand cust 1 (account account) (cost cost) (n n-0) (ncb ncb)
    (ncm ncm-0) (item item-0) (merc-conf merc-conf-0)
    (bank-conf bank-conf) (c c) (m m) (b b))
  (defstrand merc 2
    (for-bank
      (enc n-0 cost account bank-conf ncb
        (hash n-0 (hash ncm-0 item-0 merc-conf-0)) (pubk "enc" b)))
    (bank-conf-commit (hash n-0 (hash ncb bank-conf))) (cost cost)
    (n n-0) (ncm ncm-0) (item item-0) (merc-conf merc-conf-0) (mtr mtr)
    (c c) (m m) (b b))
  (precedes ((1 0) (0 0)) ((2 1) (0 0)))
  (non-orig (privk "enc" m) (privk "enc" b) (privk "sig" c))
  (uniq-orig mtr)
  (facts (neq n-0 ncb) (neq n-0 ncm-0) (neq ncm-0 ncb))
  (goals
    (forall
      ((for-bank bank-conf-commit mesg) (cost amount) (n ncm data)
        (item merchandise) (merc-conf text) (c m b name) (z strd))
      (implies
        (and (p "merc" z 1) (p "merc" "for-bank" z for-bank)
          (p "merc" "bank-conf-commit" z bank-conf-commit)
          (p "merc" "cost" z cost) (p "merc" "n" z n)
          (p "merc" "ncm" z ncm) (p "merc" "item" z item)
          (p "merc" "merc-conf" z merc-conf) (p "merc" "c" z c)
          (p "merc" "m" z m) (p "merc" "b" z b) (non (privk "enc" m))
          (non (privk "enc" b)) (non (privk "sig" c)))
        (exists ((account acct) (ncb data) (bank-conf text) (z-0 strd))
          (and
            (= for-bank
              (enc n cost account bank-conf ncb
                (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
            (= bank-conf-commit (hash n (hash ncb bank-conf)))
            (p "cust" z-0 1)
            (p "merc" "for-bank" z
              (enc n cost account bank-conf ncb
                (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
            (p "merc" "bank-conf-commit" z
              (hash n (hash ncb bank-conf)))
            (p "cust" "account" z-0 account) (p "cust" "cost" z-0 cost)
            (p "cust" "n" z-0 n) (p "cust" "ncb" z-0 ncb)
            (p "cust" "ncm" z-0 ncm) (p "cust" "item" z-0 item)
            (p "cust" "merc-conf" z-0 merc-conf)
            (p "cust" "bank-conf" z-0 bank-conf) (p "cust" "c" z-0 c)
            (p "cust" "m" z-0 m) (p "cust" "b" z-0 b) (prec z-0 0 z 0)
            (fact neq n ncb) (fact neq n ncm) (fact neq ncm ncb))))))
  (operation encryption-test (added-strand merc 2)
    (sign
      (order c m b cost
        (enc n-0 cost account bank-conf ncb
          (hash n-0 (hash ncm-0 item-0 merc-conf-0)) (pubk "enc" b)))
      (privk "sig" c)) (0 0)
    (enc n-0 cost item-0 merc-conf-0 ncm-0
      (hash n-0 (hash ncb bank-conf))
      (sign
        (order c m b cost
          (enc n-0 cost account bank-conf ncb
            (hash n-0 (hash ncm-0 item-0 merc-conf-0)) (pubk "enc" b)))
        (privk "sig" c)) (pubk "enc" m)))
  (strand-map 0 1)
  (traces
    ((recv
       (enc n cost item merc-conf ncm bank-conf-commit
         (sign
           (order c m b cost
             (enc n-0 cost account bank-conf ncb
               (hash n-0 (hash ncm-0 item-0 merc-conf-0))
               (pubk "enc" b))) (privk "sig" c)) (pubk "enc" m))))
    ((send
       (enc n-0 cost item-0 merc-conf-0 ncm-0
         (hash n-0 (hash ncb bank-conf))
         (sign
           (order c m b cost
             (enc n-0 cost account bank-conf ncb
               (hash n-0 (hash ncm-0 item-0 merc-conf-0))
               (pubk "enc" b))) (privk "sig" c)) (pubk "enc" m))))
    ((recv
       (enc n-0 cost item-0 merc-conf-0 ncm-0
         (hash n-0 (hash ncb bank-conf))
         (sign
           (order c m b cost
             (enc n-0 cost account bank-conf ncb
               (hash n-0 (hash ncm-0 item-0 merc-conf-0))
               (pubk "enc" b))) (privk "sig" c)) (pubk "enc" m)))
      (send
        (enc
          (payreq c m b (hash cost n-0) (hash ncm-0 item-0 merc-conf-0)
            mtr
            (cat
              (sign
                (order c m b cost
                  (enc n-0 cost account bank-conf ncb
                    (hash n-0 (hash ncm-0 item-0 merc-conf-0))
                    (pubk "enc" b))) (privk "sig" c))
              (enc n-0 cost account bank-conf ncb
                (hash n-0 (hash ncm-0 item-0 merc-conf-0))
                (pubk "enc" b)))) (pubk "enc" b)))))
  (label 62)
  (parent 60)
  (unrealized (0 0) (2 0))
  (maps
    ((0)
      ((for-bank
         (enc n-0 cost account bank-conf ncb
           (hash n-0 (hash ncm-0 item-0 merc-conf-0)) (pubk "enc" b)))
        (bank-conf-commit bank-conf-commit) (cost cost) (n n) (ncm ncm)
        (item item) (merc-conf merc-conf) (c c) (m m) (b b))))
  (comment "2 in cohort - 2 not yet seen"))

(defskeleton minipay
  (vars (bank-conf-commit mesg) (account acct) (cost amount)
    (n ncm n-0 ncb ncm-0 data) (item item-0 merchandise)
    (merc-conf merc-conf-0 bank-conf mtr text) (c m b name))
  (defstrand merc 1
    (for-bank
      (enc n-0 cost account bank-conf ncb
        (hash n-0 (hash ncm-0 item-0 merc-conf-0)) (pubk "enc" b)))
    (bank-conf-commit bank-conf-commit) (cost cost) (n n) (ncm ncm)
    (item item) (merc-conf merc-conf) (c c) (m m) (b b))
  (defstrand cust 1 (account account) (cost cost) (n n-0) (ncb ncb)
    (ncm ncm-0) (item item-0) (merc-conf merc-conf-0)
    (bank-conf bank-conf) (c c) (m m) (b b))
  (defstrand merc 2
    (for-bank
      (enc n-0 cost account bank-conf ncb
        (hash n-0 (hash ncm-0 item-0 merc-conf-0)) (pubk "enc" b)))
    (bank-conf-commit (hash n-0 (hash ncb bank-conf))) (cost cost)
    (n n-0) (ncm ncm-0) (item item-0) (merc-conf merc-conf-0) (mtr mtr)
    (c c) (m m) (b b))
  (precedes ((1 0) (2 0)) ((2 1) (0 0)))
  (non-orig (privk "enc" m) (privk "enc" b) (privk "sig" c))
  (uniq-orig mtr)
  (facts (neq n-0 ncb) (neq n-0 ncm-0) (neq ncm-0 ncb))
  (goals
    (forall
      ((for-bank bank-conf-commit mesg) (cost amount) (n ncm data)
        (item merchandise) (merc-conf text) (c m b name) (z strd))
      (implies
        (and (p "merc" z 1) (p "merc" "for-bank" z for-bank)
          (p "merc" "bank-conf-commit" z bank-conf-commit)
          (p "merc" "cost" z cost) (p "merc" "n" z n)
          (p "merc" "ncm" z ncm) (p "merc" "item" z item)
          (p "merc" "merc-conf" z merc-conf) (p "merc" "c" z c)
          (p "merc" "m" z m) (p "merc" "b" z b) (non (privk "enc" m))
          (non (privk "enc" b)) (non (privk "sig" c)))
        (exists ((account acct) (ncb data) (bank-conf text) (z-0 strd))
          (and
            (= for-bank
              (enc n cost account bank-conf ncb
                (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
            (= bank-conf-commit (hash n (hash ncb bank-conf)))
            (p "cust" z-0 1)
            (p "merc" "for-bank" z
              (enc n cost account bank-conf ncb
                (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
            (p "merc" "bank-conf-commit" z
              (hash n (hash ncb bank-conf)))
            (p "cust" "account" z-0 account) (p "cust" "cost" z-0 cost)
            (p "cust" "n" z-0 n) (p "cust" "ncb" z-0 ncb)
            (p "cust" "ncm" z-0 ncm) (p "cust" "item" z-0 item)
            (p "cust" "merc-conf" z-0 merc-conf)
            (p "cust" "bank-conf" z-0 bank-conf) (p "cust" "c" z-0 c)
            (p "cust" "m" z-0 m) (p "cust" "b" z-0 b) (prec z-0 0 z 0)
            (fact neq n ncb) (fact neq n ncm) (fact neq ncm ncb))))))
  (operation encryption-test (displaced 3 1 cust 1)
    (sign
      (order c m b cost
        (enc n-0 cost account bank-conf ncb
          (hash n-0 (hash ncm-0 item-0 merc-conf-0)) (pubk "enc" b)))
      (privk "sig" c)) (2 0))
  (strand-map 0 1 2)
  (traces
    ((recv
       (enc n cost item merc-conf ncm bank-conf-commit
         (sign
           (order c m b cost
             (enc n-0 cost account bank-conf ncb
               (hash n-0 (hash ncm-0 item-0 merc-conf-0))
               (pubk "enc" b))) (privk "sig" c)) (pubk "enc" m))))
    ((send
       (enc n-0 cost item-0 merc-conf-0 ncm-0
         (hash n-0 (hash ncb bank-conf))
         (sign
           (order c m b cost
             (enc n-0 cost account bank-conf ncb
               (hash n-0 (hash ncm-0 item-0 merc-conf-0))
               (pubk "enc" b))) (privk "sig" c)) (pubk "enc" m))))
    ((recv
       (enc n-0 cost item-0 merc-conf-0 ncm-0
         (hash n-0 (hash ncb bank-conf))
         (sign
           (order c m b cost
             (enc n-0 cost account bank-conf ncb
               (hash n-0 (hash ncm-0 item-0 merc-conf-0))
               (pubk "enc" b))) (privk "sig" c)) (pubk "enc" m)))
      (send
        (enc
          (payreq c m b (hash cost n-0) (hash ncm-0 item-0 merc-conf-0)
            mtr
            (cat
              (sign
                (order c m b cost
                  (enc n-0 cost account bank-conf ncb
                    (hash n-0 (hash ncm-0 item-0 merc-conf-0))
                    (pubk "enc" b))) (privk "sig" c))
              (enc n-0 cost account bank-conf ncb
                (hash n-0 (hash ncm-0 item-0 merc-conf-0))
                (pubk "enc" b)))) (pubk "enc" b)))))
  (label 63)
  (parent 62)
  (unrealized (0 0))
  (maps
    ((0)
      ((for-bank
         (enc n-0 cost account bank-conf ncb
           (hash n-0 (hash ncm-0 item-0 merc-conf-0)) (pubk "enc" b)))
        (bank-conf-commit bank-conf-commit) (cost cost) (n n) (ncm ncm)
        (item item) (merc-conf merc-conf) (c c) (m m) (b b))))
  (comment "1 in cohort - 1 not yet seen"))

(defskeleton minipay
  (vars (bank-conf-commit mesg) (account acct) (cost amount)
    (n ncm n-0 ncb ncm-0 data) (item item-0 merchandise)
    (merc-conf merc-conf-0 bank-conf mtr text) (c m b name))
  (defstrand merc 1
    (for-bank
      (enc n-0 cost account bank-conf ncb
        (hash n-0 (hash ncm-0 item-0 merc-conf-0)) (pubk "enc" b)))
    (bank-conf-commit bank-conf-commit) (cost cost) (n n) (ncm ncm)
    (item item) (merc-conf merc-conf) (c c) (m m) (b b))
  (defstrand cust 1 (account account) (cost cost) (n n-0) (ncb ncb)
    (ncm ncm-0) (item item-0) (merc-conf merc-conf-0)
    (bank-conf bank-conf) (c c) (m m) (b b))
  (defstrand merc 2
    (for-bank
      (enc n-0 cost account bank-conf ncb
        (hash n-0 (hash ncm-0 item-0 merc-conf-0)) (pubk "enc" b)))
    (bank-conf-commit (hash n-0 (hash ncb bank-conf))) (cost cost)
    (n n-0) (ncm ncm-0) (item item-0) (merc-conf merc-conf-0) (mtr mtr)
    (c c) (m m) (b b))
  (defstrand cust 1 (account account) (cost cost) (n n-0) (ncb ncb)
    (ncm ncm-0) (item item-0) (merc-conf merc-conf-0)
    (bank-conf bank-conf) (c c) (m m) (b b))
  (precedes ((1 0) (0 0)) ((2 1) (0 0)) ((3 0) (2 0)))
  (non-orig (privk "enc" m) (privk "enc" b) (privk "sig" c))
  (uniq-orig mtr)
  (facts (neq n-0 ncb) (neq n-0 ncm-0) (neq ncm-0 ncb))
  (goals
    (forall
      ((for-bank bank-conf-commit mesg) (cost amount) (n ncm data)
        (item merchandise) (merc-conf text) (c m b name) (z strd))
      (implies
        (and (p "merc" z 1) (p "merc" "for-bank" z for-bank)
          (p "merc" "bank-conf-commit" z bank-conf-commit)
          (p "merc" "cost" z cost) (p "merc" "n" z n)
          (p "merc" "ncm" z ncm) (p "merc" "item" z item)
          (p "merc" "merc-conf" z merc-conf) (p "merc" "c" z c)
          (p "merc" "m" z m) (p "merc" "b" z b) (non (privk "enc" m))
          (non (privk "enc" b)) (non (privk "sig" c)))
        (exists ((account acct) (ncb data) (bank-conf text) (z-0 strd))
          (and
            (= for-bank
              (enc n cost account bank-conf ncb
                (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
            (= bank-conf-commit (hash n (hash ncb bank-conf)))
            (p "cust" z-0 1)
            (p "merc" "for-bank" z
              (enc n cost account bank-conf ncb
                (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
            (p "merc" "bank-conf-commit" z
              (hash n (hash ncb bank-conf)))
            (p "cust" "account" z-0 account) (p "cust" "cost" z-0 cost)
            (p "cust" "n" z-0 n) (p "cust" "ncb" z-0 ncb)
            (p "cust" "ncm" z-0 ncm) (p "cust" "item" z-0 item)
            (p "cust" "merc-conf" z-0 merc-conf)
            (p "cust" "bank-conf" z-0 bank-conf) (p "cust" "c" z-0 c)
            (p "cust" "m" z-0 m) (p "cust" "b" z-0 b) (prec z-0 0 z 0)
            (fact neq n ncb) (fact neq n ncm) (fact neq ncm ncb))))))
  (operation encryption-test (added-strand cust 1)
    (sign
      (order c m b cost
        (enc n-0 cost account bank-conf ncb
          (hash n-0 (hash ncm-0 item-0 merc-conf-0)) (pubk "enc" b)))
      (privk "sig" c)) (2 0))
  (strand-map 0 1 2)
  (traces
    ((recv
       (enc n cost item merc-conf ncm bank-conf-commit
         (sign
           (order c m b cost
             (enc n-0 cost account bank-conf ncb
               (hash n-0 (hash ncm-0 item-0 merc-conf-0))
               (pubk "enc" b))) (privk "sig" c)) (pubk "enc" m))))
    ((send
       (enc n-0 cost item-0 merc-conf-0 ncm-0
         (hash n-0 (hash ncb bank-conf))
         (sign
           (order c m b cost
             (enc n-0 cost account bank-conf ncb
               (hash n-0 (hash ncm-0 item-0 merc-conf-0))
               (pubk "enc" b))) (privk "sig" c)) (pubk "enc" m))))
    ((recv
       (enc n-0 cost item-0 merc-conf-0 ncm-0
         (hash n-0 (hash ncb bank-conf))
         (sign
           (order c m b cost
             (enc n-0 cost account bank-conf ncb
               (hash n-0 (hash ncm-0 item-0 merc-conf-0))
               (pubk "enc" b))) (privk "sig" c)) (pubk "enc" m)))
      (send
        (enc
          (payreq c m b (hash cost n-0) (hash ncm-0 item-0 merc-conf-0)
            mtr
            (cat
              (sign
                (order c m b cost
                  (enc n-0 cost account bank-conf ncb
                    (hash n-0 (hash ncm-0 item-0 merc-conf-0))
                    (pubk "enc" b))) (privk "sig" c))
              (enc n-0 cost account bank-conf ncb
                (hash n-0 (hash ncm-0 item-0 merc-conf-0))
                (pubk "enc" b)))) (pubk "enc" b))))
    ((send
       (enc n-0 cost item-0 merc-conf-0 ncm-0
         (hash n-0 (hash ncb bank-conf))
         (sign
           (order c m b cost
             (enc n-0 cost account bank-conf ncb
               (hash n-0 (hash ncm-0 item-0 merc-conf-0))
               (pubk "enc" b))) (privk "sig" c)) (pubk "enc" m)))))
  (label 64)
  (parent 62)
  (unrealized (0 0))
  (maps
    ((0)
      ((for-bank
         (enc n-0 cost account bank-conf ncb
           (hash n-0 (hash ncm-0 item-0 merc-conf-0)) (pubk "enc" b)))
        (bank-conf-commit bank-conf-commit) (cost cost) (n n) (ncm ncm)
        (item item) (merc-conf merc-conf) (c c) (m m) (b b))))
  (comment "1 in cohort - 1 not yet seen"))

(defskeleton minipay
  (vars (account acct) (cost amount) (n ncb ncm data) (item merchandise)
    (merc-conf bank-conf mtr text) (c m b name))
  (defstrand merc 1
    (for-bank
      (enc n cost account bank-conf ncb
        (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
    (bank-conf-commit (hash n (hash ncb bank-conf))) (cost cost) (n n)
    (ncm ncm) (item item) (merc-conf merc-conf) (c c) (m m) (b b))
  (defstrand cust 1 (account account) (cost cost) (n n) (ncb ncb)
    (ncm ncm) (item item) (merc-conf merc-conf) (bank-conf bank-conf)
    (c c) (m m) (b b))
  (defstrand merc 2
    (for-bank
      (enc n cost account bank-conf ncb
        (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
    (bank-conf-commit (hash n (hash ncb bank-conf))) (cost cost) (n n)
    (ncm ncm) (item item) (merc-conf merc-conf) (mtr mtr) (c c) (m m)
    (b b))
  (precedes ((1 0) (2 0)) ((2 1) (0 0)))
  (non-orig (privk "enc" m) (privk "enc" b) (privk "sig" c))
  (uniq-orig mtr)
  (facts (neq n ncb) (neq n ncm) (neq ncm ncb))
  (goals
    (forall
      ((for-bank bank-conf-commit mesg) (cost amount) (n ncm data)
        (item merchandise) (merc-conf text) (c m b name) (z strd))
      (implies
        (and (p "merc" z 1) (p "merc" "for-bank" z for-bank)
          (p "merc" "bank-conf-commit" z bank-conf-commit)
          (p "merc" "cost" z cost) (p "merc" "n" z n)
          (p "merc" "ncm" z ncm) (p "merc" "item" z item)
          (p "merc" "merc-conf" z merc-conf) (p "merc" "c" z c)
          (p "merc" "m" z m) (p "merc" "b" z b) (non (privk "enc" m))
          (non (privk "enc" b)) (non (privk "sig" c)))
        (exists ((account acct) (ncb data) (bank-conf text) (z-0 strd))
          (and
            (= for-bank
              (enc n cost account bank-conf ncb
                (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
            (= bank-conf-commit (hash n (hash ncb bank-conf)))
            (p "cust" z-0 1)
            (p "merc" "for-bank" z
              (enc n cost account bank-conf ncb
                (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
            (p "merc" "bank-conf-commit" z
              (hash n (hash ncb bank-conf)))
            (p "cust" "account" z-0 account) (p "cust" "cost" z-0 cost)
            (p "cust" "n" z-0 n) (p "cust" "ncb" z-0 ncb)
            (p "cust" "ncm" z-0 ncm) (p "cust" "item" z-0 item)
            (p "cust" "merc-conf" z-0 merc-conf)
            (p "cust" "bank-conf" z-0 bank-conf) (p "cust" "c" z-0 c)
            (p "cust" "m" z-0 m) (p "cust" "b" z-0 b) (prec z-0 0 z 0)
            (fact neq n ncb) (fact neq n ncm) (fact neq ncm ncb))))))
  (operation encryption-test
    (contracted (bank-conf-commit (hash n (hash ncb bank-conf))) (n-0 n)
      (ncm-0 ncm) (item-0 item) (merc-conf-0 merc-conf))
    (sign
      (order c m b cost
        (enc n cost account bank-conf ncb
          (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
      (privk "sig" c)) (0 0)
    (enc n cost item merc-conf ncm (hash n (hash ncb bank-conf))
      (sign
        (order c m b cost
          (enc n cost account bank-conf ncb
            (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
        (privk "sig" c)) (pubk "enc" m))
    (enc
      (payreq c m b (hash cost n) (hash ncm item merc-conf) mtr/*
        (cat
          (sign
            (order c m b cost
              (enc n cost account bank-conf ncb
                (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
            (privk "sig" c))
          (enc n cost account bank-conf ncb
            (hash n (hash ncm item merc-conf)) (pubk "enc" b))))
      (pubk "enc" b)))
  (strand-map 0 1 2)
  (traces
    ((recv
       (enc n cost item merc-conf ncm (hash n (hash ncb bank-conf))
         (sign
           (order c m b cost
             (enc n cost account bank-conf ncb
               (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
           (privk "sig" c)) (pubk "enc" m))))
    ((send
       (enc n cost item merc-conf ncm (hash n (hash ncb bank-conf))
         (sign
           (order c m b cost
             (enc n cost account bank-conf ncb
               (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
           (privk "sig" c)) (pubk "enc" m))))
    ((recv
       (enc n cost item merc-conf ncm (hash n (hash ncb bank-conf))
         (sign
           (order c m b cost
             (enc n cost account bank-conf ncb
               (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
           (privk "sig" c)) (pubk "enc" m)))
      (send
        (enc
          (payreq c m b (hash cost n) (hash ncm item merc-conf) mtr
            (cat
              (sign
                (order c m b cost
                  (enc n cost account bank-conf ncb
                    (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
                (privk "sig" c))
              (enc n cost account bank-conf ncb
                (hash n (hash ncm item merc-conf)) (pubk "enc" b))))
          (pubk "enc" b)))))
  (label 65)
  (parent 63)
  (realized)
  (seen 61)
  (seen-ops (61 (homomorphism-check 0 1)))
  (satisfies yes)
  (maps
    ((0)
      ((for-bank
         (enc n cost account bank-conf ncb
           (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
        (bank-conf-commit (hash n (hash ncb bank-conf))) (cost cost)
        (n n) (ncm ncm) (item item) (merc-conf merc-conf) (c c) (m m)
        (b b))))
  (origs (mtr (2 1))))

(defskeleton minipay
  (vars (account acct) (cost amount) (n ncb ncm data) (item merchandise)
    (merc-conf bank-conf mtr text) (c m b name))
  (defstrand merc 1
    (for-bank
      (enc n cost account bank-conf ncb
        (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
    (bank-conf-commit (hash n (hash ncb bank-conf))) (cost cost) (n n)
    (ncm ncm) (item item) (merc-conf merc-conf) (c c) (m m) (b b))
  (defstrand cust 1 (account account) (cost cost) (n n) (ncb ncb)
    (ncm ncm) (item item) (merc-conf merc-conf) (bank-conf bank-conf)
    (c c) (m m) (b b))
  (defstrand merc 2
    (for-bank
      (enc n cost account bank-conf ncb
        (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
    (bank-conf-commit (hash n (hash ncb bank-conf))) (cost cost) (n n)
    (ncm ncm) (item item) (merc-conf merc-conf) (mtr mtr) (c c) (m m)
    (b b))
  (defstrand cust 1 (account account) (cost cost) (n n) (ncb ncb)
    (ncm ncm) (item item) (merc-conf merc-conf) (bank-conf bank-conf)
    (c c) (m m) (b b))
  (precedes ((1 0) (0 0)) ((2 1) (0 0)) ((3 0) (2 0)))
  (non-orig (privk "enc" m) (privk "enc" b) (privk "sig" c))
  (uniq-orig mtr)
  (facts (neq n ncb) (neq n ncm) (neq ncm ncb))
  (goals
    (forall
      ((for-bank bank-conf-commit mesg) (cost amount) (n ncm data)
        (item merchandise) (merc-conf text) (c m b name) (z strd))
      (implies
        (and (p "merc" z 1) (p "merc" "for-bank" z for-bank)
          (p "merc" "bank-conf-commit" z bank-conf-commit)
          (p "merc" "cost" z cost) (p "merc" "n" z n)
          (p "merc" "ncm" z ncm) (p "merc" "item" z item)
          (p "merc" "merc-conf" z merc-conf) (p "merc" "c" z c)
          (p "merc" "m" z m) (p "merc" "b" z b) (non (privk "enc" m))
          (non (privk "enc" b)) (non (privk "sig" c)))
        (exists ((account acct) (ncb data) (bank-conf text) (z-0 strd))
          (and
            (= for-bank
              (enc n cost account bank-conf ncb
                (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
            (= bank-conf-commit (hash n (hash ncb bank-conf)))
            (p "cust" z-0 1)
            (p "merc" "for-bank" z
              (enc n cost account bank-conf ncb
                (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
            (p "merc" "bank-conf-commit" z
              (hash n (hash ncb bank-conf)))
            (p "cust" "account" z-0 account) (p "cust" "cost" z-0 cost)
            (p "cust" "n" z-0 n) (p "cust" "ncb" z-0 ncb)
            (p "cust" "ncm" z-0 ncm) (p "cust" "item" z-0 item)
            (p "cust" "merc-conf" z-0 merc-conf)
            (p "cust" "bank-conf" z-0 bank-conf) (p "cust" "c" z-0 c)
            (p "cust" "m" z-0 m) (p "cust" "b" z-0 b) (prec z-0 0 z 0)
            (fact neq n ncb) (fact neq n ncm) (fact neq ncm ncb))))))
  (operation encryption-test
    (contracted (bank-conf-commit (hash n (hash ncb bank-conf))) (n-0 n)
      (ncm-0 ncm) (item-0 item) (merc-conf-0 merc-conf))
    (sign
      (order c m b cost
        (enc n cost account bank-conf ncb
          (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
      (privk "sig" c)) (0 0)
    (enc n cost item merc-conf ncm (hash n (hash ncb bank-conf))
      (sign
        (order c m b cost
          (enc n cost account bank-conf ncb
            (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
        (privk "sig" c)) (pubk "enc" m))
    (enc
      (payreq c m b (hash cost n) (hash ncm item merc-conf) mtr/*
        (cat
          (sign
            (order c m b cost
              (enc n cost account bank-conf ncb
                (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
            (privk "sig" c))
          (enc n cost account bank-conf ncb
            (hash n (hash ncm item merc-conf)) (pubk "enc" b))))
      (pubk "enc" b)))
  (strand-map 0 1 2 3)
  (traces
    ((recv
       (enc n cost item merc-conf ncm (hash n (hash ncb bank-conf))
         (sign
           (order c m b cost
             (enc n cost account bank-conf ncb
               (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
           (privk "sig" c)) (pubk "enc" m))))
    ((send
       (enc n cost item merc-conf ncm (hash n (hash ncb bank-conf))
         (sign
           (order c m b cost
             (enc n cost account bank-conf ncb
               (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
           (privk "sig" c)) (pubk "enc" m))))
    ((recv
       (enc n cost item merc-conf ncm (hash n (hash ncb bank-conf))
         (sign
           (order c m b cost
             (enc n cost account bank-conf ncb
               (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
           (privk "sig" c)) (pubk "enc" m)))
      (send
        (enc
          (payreq c m b (hash cost n) (hash ncm item merc-conf) mtr
            (cat
              (sign
                (order c m b cost
                  (enc n cost account bank-conf ncb
                    (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
                (privk "sig" c))
              (enc n cost account bank-conf ncb
                (hash n (hash ncm item merc-conf)) (pubk "enc" b))))
          (pubk "enc" b))))
    ((send
       (enc n cost item merc-conf ncm (hash n (hash ncb bank-conf))
         (sign
           (order c m b cost
             (enc n cost account bank-conf ncb
               (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
           (privk "sig" c)) (pubk "enc" m)))))
  (label 66)
  (parent 64)
  (realized)
  (seen 61)
  (seen-ops (61 (homomorphism-check 0 1)))
  (satisfies yes)
  (maps
    ((0)
      ((for-bank
         (enc n cost account bank-conf ncb
           (hash n (hash ncm item merc-conf)) (pubk "enc" b)))
        (bank-conf-commit (hash n (hash ncb bank-conf))) (cost cost)
        (n n) (ncm ncm) (item item) (merc-conf merc-conf) (c c) (m m)
        (b b))))
  (origs (mtr (2 1))))

(comment "Nothing left to do")
