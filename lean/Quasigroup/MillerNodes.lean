import Quasigroup.MillerCount
import Quasigroup.MillerOutput

/-! A quasipolynomial bound for the number of nodes of the executable generator algorithm. The potential uses generated sets only as a proof device. -/
set_option autoImplicit false
namespace QIso.Miller
open Finset Equiv Short Schreier Glue Soluble
universe u v w
variable {α : Type u} [DecidableEq α] [Fintype α] {P Q : Table α}
  {x y z : α} {f : Perm α} {n k b : ℕ}
namespace Order
variable (d : Order α) (P Q : Table α) (nextStep : Partial α → Report α)
  (s : Partial α)
open Reserve
variable [Nonempty α]

theorem leaves (b k : ℕ) : Count k (Fintype.card α^b) (s.leaf P Q) :=
  Count.terminal (pow_pos Fintype.card_pos _) (s.leaf_size P Q).1 (s.leaf_size P Q).2

theorem nodes (k : ℕ) (r : Enough P s.keys b) :
    Count k (Fintype.card α^b) (d.search P Q k s) := by
  induction k generalizing s b with
  | zero => exact leaves P Q _ _ _
  | succ k ih =>
    have offer_le (x y : α) (h : x ∉ s.keys) {t : ℕ}
        (e : Enough P (insert x s.keys) t) :
        Count k (Fintype.card α^t) (offer (d.search P Q k) s h y) := by
      unfold offer
      split
      · exact ih _ e
      exact Count.failure (pow_pos Fintype.card_pos _)
    rw [search,step]
    split
    · cases d.next P s.keys with
      | done _ => exact leaves P Q _ _ _
      | product i j _ _ h =>
        exact Count.more (pow_pos Fintype.card_pos _) (offer_le _ _ h (keep P _ r _))
      | root x h cl =>
        obtain ⟨t,rfl,e⟩ := spend P _ r cl h
        rw [pow_succ']
        exact Count.gather d _ (pow_pos Fintype.card_pos _) (fun y => offer_le _ y h e)
    exact Count.failure (pow_pos Fintype.card_pos _)

theorem budget : Count (Fintype.card α)
    (Fintype.card α^((Fintype.card α).log2+1)) (d.solve P Q) :=
  d.nodes P Q _ _ (initial P _)

end Order

end QIso.Miller

