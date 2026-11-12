;; Regression context: CPSA 4.4.9 allowed distinct role locations to collapse in state segments.
;; Required behavior: Preserve unique state locations at input and during search.

(herald "State locations collapse during receive solving")

;; Both starting skeletons have distinct locations.  The unrealized receive
;; requires a ciphertext under a non-originating key.  The only sender uses
;; the same location twice inside that ciphertext, so adding it forces the
;; receiver's l0 and l1 to unify during search, not during input loading.
;;
;; Both inputs must load successfully, but neither search may produce a shape.
;; CPSA 4.4.9 lacked the instance check and produced shapes containing
;; two stores or two loads at the same location.
(defprotocol location-collapse-search basic
  (defrole double-store
    (vars (l0 l1 locn) (k skey))
    (trace
      (stor l0 "first")
      (stor l1 "second")
      (recv (enc "collapse" l0 l1 k))))
  (defrole double-load
    (vars (l0 l1 locn) (k skey))
    (trace
      (load l0 "first")
      (load l1 "second")
      (recv (enc "collapse" l0 l1 k))))
  (defrole same-location-sender
    (vars (l locn) (k skey))
    (trace
      (send (enc "collapse" l l k)))))

(defskeleton location-collapse-search
  (vars (l0 l1 locn) (k skey))
  (defstrand double-store 3 (l0 l0) (l1 l1) (k k))
  (non-orig k))

(defskeleton location-collapse-search
  (vars (l0 l1 locn) (k skey))
  (defstrand double-load 3 (l0 l0) (l1 l1) (k k))
  (non-orig k))
