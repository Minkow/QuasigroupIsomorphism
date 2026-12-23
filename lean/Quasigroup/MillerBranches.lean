import Quasigroup.MillerSearch

/-! Inconsistent images can be rejected with no recursive call. A forced product preserves the previous solution set, and the union over possible root images covers it exactly. -/
set_option autoImplicit false
namespace QIso.Miller
open Finset Equiv Short Schreier Glue Soluble
universe u v w
variable {α : Type u} [DecidableEq α] [Fintype α] {P Q : Table α}
  {x y z : α} {f : Perm α} {n k b : ℕ}
namespace Order
variable (d : Order α) (P Q : Table α) (nextStep : Partial α → Report α)
  (s : Partial α)
variable (recOk : ∀ t : Partial α, s.keys.card < t.keys.card → t.Exact P Q (nextStep t))

omit [Fintype α] in
theorem put_grows (hx : x ∉ s.keys) (hy : y ∉ s.used) :
    s.keys.card < (s.put hx hy).keys.card := by
  change _ < (insert x s.keys).card
  rw [card_insert_of_notMem hx]
  omega

include recOk
omit [Fintype α]
theorem offer_ok (hx : x ∉ s.keys) (y : α) (f : Perm α) :
    (reply (offer nextStep s hx y).state).denotes f ↔ s.allows P Q f ∧ f x = y := by
  unfold offer
  split
  next h =>
    exact ((recOk _ (put_grows s hx h)) f).symm.trans (s.add_iff P Q hx h f)
  next h =>
    refine ⟨False.elim,?_⟩
    rintro ⟨a,rfl⟩
    exact (h (s.free hx a.2)).elim

theorem force_ok (i : x ∈ s.keys) (j : y ∈ s.keys) (h : P.mul x y ∉ s.keys) :
    s.Exact P Q (countOne (offer nextStep s h (Q.mul (s.imageAt x) (s.imageAt y)))) := by
  intro f
  refine Iff.trans ?_ (offer_ok P Q nextStep s recOk h _ f).symm
  exact ⟨fun e => ⟨e,s.forced P Q e i j⟩,fun e => e.1⟩

theorem options_ok (hx : x ∉ s.keys) (f : Perm α) :
    s.allows P Q f ↔
      ∃ v ∈ (d.list.map (offer nextStep s hx)).map Outcome.state, (reply v).denotes f := by
  constructor
  · intro h
    exact ⟨_,List.mem_map_of_mem (List.mem_map_of_mem (d.full (f x))),
      (offer_ok P Q nextStep s recOk hx _ f).mpr ⟨h,rfl⟩⟩
  rintro ⟨v,m,e⟩
  obtain ⟨w,i,rfl⟩ := List.mem_map.mp m
  obtain ⟨y,_,rfl⟩ := List.mem_map.mp i
  exact ((offer_ok P Q nextStep s recOk hx y f).mp e).1

end Order

end QIso.Miller

