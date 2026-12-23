import Quasigroup.IsolationResult

/-! The ambient kernel after taking several restricted projections is exactly the intersection of the inverse images of the local kernels. This holds without independence or a surjectivity condition on the joint map. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Isolation
open Subgroup Separation Cross
universe u v w z
variable {G : Type u} [Group G] {W : Type u} [Group W] {π : G →* W}
    {H U : Subgroup G} {p l a b : ℕ}
variable {I : Type v} {C : I → Type u} [∀ i, Group (C i)]
  (B : ∀ i, Projection G (C i))

def Projection.hidden (D : Projection G W) : Subgroup G :=
  (D.q.ker.map D.cut.subtype).comap D.view

theorem Projection.exact (D : Projection G W) (x : G) :
    x ∈ D.hidden ↔ ∃ z : D.cut, D.view x = z.val ∧ D.q z = 1 := by
  constructor
  · rintro ⟨z,h,a⟩
    exact ⟨z,a.symm,h⟩
  rintro ⟨z,h,a⟩
  exact ⟨z,a,h.symm⟩

theorem Projection.hidden_le (D : Projection G W) : D.hidden ≤ D.domain := by
  intro x m
  obtain ⟨z,r,h⟩ := (D.exact x).mp m
  exact show D.view x ∈ D.cut from r.symm ▸ z.property

theorem ambient_kernel :
    (combined B).ker.map (joint B).subtype = ⨅ i, (B i).hidden := by
  apply le_antisymm
  · rintro _ ⟨x,h,rfl⟩
    apply Subgroup.mem_iInf.mpr
    intro i
    exact ((B i).exact _).mpr ⟨extract B i x,rfl,congrFun (MonoidHom.mem_ker.mp h) i⟩
  intro x h
  have t : x ∈ joint B :=
    Subgroup.mem_iInf.mpr (fun i => (B i).hidden_le (Subgroup.mem_iInf.mp h i))
  refine ⟨⟨x,t⟩,MonoidHom.mem_ker.mpr ?_,rfl⟩
  ext i
  obtain ⟨z,u,v⟩ := ((B i).exact x).mp (Subgroup.mem_iInf.mp h i)
  rw [combined_apply,show extract B i ⟨x,t⟩ = z from Subtype.ext u]
  exact v

end QIso.Isolation

