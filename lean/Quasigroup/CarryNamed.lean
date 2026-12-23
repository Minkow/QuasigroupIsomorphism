import Quasigroup.CarryClosure

/-! One designated target color for each generating orbit suffices, even if many other named sets overlap the chosen ones. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Carry
open Finset Equiv Geometry Follow Factors
universe u v w t
variable {α G Γ Λ : Type u} [Group G] [Group Γ] [Group Λ]
  [Fintype α] {P Q : Table α} {H H' : Stage P} {K K' : Stage Q}
  {m n z k : ℕ} {b : ℝ} {A B : Subgroup (Perm α)}
variable {o : Sheet H K} {v : Sheet H' K'} {f g : Perm α}

structure Named (H : Stage P) (v : Sheet H' K') where
  list : Finset H.Orbits
  generates : H.spanned list = H'.S
  label : ∀ i ∈ list, ∃ t : Set α, ∀ f ∈ v.data.read.accepts, ∀ x ∈ H'.S,
    H.index x = i ↔ f x ∈ t

namespace Named
variable (w : Named H v) (d : Hit v)

include w in
theorem old : H.S ⊆ H'.S := w.generates ▸ H.contains _

def set (i : ↥w.list) := {x | H.index x = i.val}

theorem sub (i : ↥w.list) {x : α} (h : x ∈ w.set i) : x ∈ H'.S :=
  w.generates ▸ H.contains_name (show H.index x ∈ w.list from
    (show H.index x = i.val from h).symm ▸ i.property)

theorem stable (h : f ∈ d.group) (i : ↥w.list) (x : α) : f x ∈ w.set i ↔ x ∈ w.set i := by
  by_cases inside : x ∈ H'.S
  · obtain ⟨t,u⟩ := w.label i i.property
    exact (u _ d.base _ ((d.moves h x).mpr inside)).trans (u _ (d.allows h) _ inside).symm
  rw [d.outside h x inside]

theorem one (i : ↥w.list) :
    ∃ x ∈ w.set i, w.set i ⊆ P.gen (↑H.S ∪ {x}) := by
  obtain ⟨x,h⟩ := H.onto i.val
  refine ⟨x,h,?_⟩
  intro y hy
  have e := H.same.mp (h.trans (show H.index y = i.val from hy).symm)
  exact (P.reach_inside (fun _ t => P.seed (↑H.S ∪ {x}) (Or.inl t)) (P.gen_closed _) e).mp
    (P.seed _ (Or.inr rfl))

theorem spans (h : f ∈ d.group) (fix : ∀ x ∈ H.S, f x = x)
    (s : ∀ i : ↥w.list, ∀ x ∈ w.set i, f x = x) : f = 1 := by
  let X := {y | H.index y = H.root ∨ H.index y ∈ w.list}
  have eq : (↑H'.S : Set α) = P.gen X := by
    rw [← w.generates]
    exact Set.ext fun _ => H.member
  refine d.enough h ((P.seed X).trans_eq eq.symm) eq.subset ?_
  rintro x (hx|hx)
  · exact fix x ((H.root_iff x).mp hx)
  exact s ⟨_,hx⟩ x rfl

end Named

end QIso.Carry

