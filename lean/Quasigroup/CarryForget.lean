import Quasigroup.CarryHit

/-! Restriction of a successful child induces a homomorphism to the old source group. Its image is allowed to be proper. -/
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
namespace Hit
variable (a : Hit o) (d : Hit v) (le : v.data.read.accepts ⊆ o.data.read.accepts)

omit [Fintype α]

include le in
theorem restricts {f : Perm α} (m : f ∈ d.group) :
    ∃ p ∈ a.group, Set.EqOn f p ↑H.S := by
  obtain ⟨x,i,t⟩ := (a.read_iff _).mp (le d.base)
  obtain ⟨y,j,w⟩ := (a.read_iff _).mp (le (d.allows m))
  refine ⟨x⁻¹*y,a.group.mul_mem (a.group.inv_mem i) j,fun z h => ?_⟩
  apply d.r.injective
  have e : (x⁻¹*y) z ∈ H.S := (a.moves (a.group.mul_mem (a.group.inv_mem i) j) z).mpr h
  rw [← t _ e,Perm.mul_apply,Perm.apply_inv_self,w z h]
  rfl

def prev : d.group →* a.group where
  toFun p := ⟨(a.restricts d le p.property).choose,(a.restricts d le p.property).choose_spec.1⟩
  map_one' := by
    apply Subtype.ext
    apply a.unique (a.restricts d le d.group.one_mem).choose_spec.1 a.group.one_mem
    exact (a.restricts d le d.group.one_mem).choose_spec.2.symm
  map_mul' p q := by
    apply Subtype.ext
    apply a.unique (a.restricts d le (p*q).property).choose_spec.1
      (a.group.mul_mem (a.restricts d le p.property).choose_spec.1
        (a.restricts d le q.property).choose_spec.1)
    intro x hx
    have ep := (a.restricts d le p.property).choose_spec.2
    have eq := (a.restricts d le q.property).choose_spec.2
    refine ((a.restricts d le (p*q).property).choose_spec.2 hx).symm.trans ?_
    change p.val (q.val x) = _
    rw [eq hx]
    exact ep ((a.moves (a.restricts d le q.property).choose_spec.1 _).mpr hx)

theorem prev_eq (p : d.group) (x : α) (i : x ∈ H.S) :
    (a.prev d le p).val x = p.val x := ((a.restricts d le p.property).choose_spec.2 i).symm

include a le in
theorem old (h : f ∈ d.group) (x : α) : f x ∈ H.S ↔ x ∈ H.S := by
  constructor
  · intro i
    have e := a.prev_eq d le ⟨f⁻¹,d.group.inv_mem h⟩ _ i
    change _ = f⁻¹ (f x) at e
    rw [Perm.inv_apply_self] at e
    exact e ▸ (a.moves (a.prev d le ⟨f⁻¹,d.group.inv_mem h⟩).property _).mpr i
  intro i
  exact (a.prev_eq d le ⟨f,h⟩ x i) ▸ (a.moves (a.prev d le ⟨f,h⟩).property x).mpr i

end Hit

end QIso.Carry

