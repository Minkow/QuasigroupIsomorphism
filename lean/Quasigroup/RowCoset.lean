import Mathlib.Algebra.Group.Subgroup.Map
import Quasigroup.LocalRows
import Quasigroup.Merge

/-! Returning the complete transporter, first on the allowed group
with auxiliary coordinates and then under any homomorphic projection. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Glue
open Finset
universe u v w t a b c
variable {α : Type u} {β : Type v} {γ : Type w} {ι : Type t} {κ : Type a}
    {P : Table α} {Q : Table β} {R : Table γ}
variable {σ : Type b} {τ : Type c} {arity : σ → ℕ} {a : ℕ}

namespace Global
variable {c : Paint α arity τ} {d : Paint β arity τ} {w : Paint γ arity τ}
    {e : α ≃ β} {f : β ≃ γ}

theorem refl (P : Table α) (c : Paint α arity τ) :
    Global P P c c (Equiv.refl _) := ⟨P.iso_id,fun _ _ _ => rfl⟩

theorem trans (a : Global P Q c d e) (b : Global Q R d w f) :
    Global P R c w (e.trans f) :=
  ⟨P.iso_trans Q R a.1 b.1,fun i x hx =>
    (a.2 i x hx).trans (b.2 i (e ∘ x) (fun _ => trivial))⟩

theorem symm (a : Global P Q c d e) : Global Q P d c e.symm := by
  refine ⟨P.iso_symm Q a.1,?_⟩
  intro i x _
  have h := a.2 i (e.symm ∘ x) (fun _ => trivial)
  simpa [Function.comp_def] using h.symm

def aut (P : Table α) (c : Paint α arity τ) : Subgroup (Equiv.Perm α) where
  carrier := {g | Global P P c c g}
  one_mem' := refl _ _
  mul_mem' := fun hg hh => trans hh hg
  inv_mem' := fun h => symm h

end Global

namespace Batches
variable {B : Batches α ι} {G : Type*} [Group G] {U : Type*} [Group U]
    {c : Paint α arity τ} {d : Paint β arity τ} (p : G →* Equiv.Perm α) (e : α ≃ β)

theorem returned (enough : 3 ≤ a) (short : ∀ i, arity i ≤ a) {g : G}
    (ok : B.lists a P Q c d ((p g).trans e)) (x : G) :
    B.lists a P Q c d ((p x).trans e) ↔ x ∈ coset g ((Global.aut P c).comap p) := by
  rw [exact enough short] at ok ⊢
  change _ ↔ Global P P c c (p (g⁻¹ * x))
  rw [map_mul,map_inv]
  constructor
  · intro h
    have v := Global.trans h ok.symm
    have t : ((p x).trans e).trans ((p g).trans e).symm = (p g)⁻¹ * p x := by ext; simp; rfl
    rwa [t] at v
  intro h
  have v := Global.trans h ok
  have t : ((p g)⁻¹ * p x).trans ((p g).trans e) = (p x).trans e := by ext; simp
  rwa [t] at v

theorem projected (π : G →* U) (enough : 3 ≤ a) (short : ∀ i, arity i ≤ a) {g : G}
    (ok : B.lists a P Q c d ((p g).trans e)) :
    π '' {x | B.lists a P Q c d ((p x).trans e)} =
      coset (π g) (((Global.aut P c).comap p).map π) := by
  ext u
  constructor
  · rintro ⟨x,h,rfl⟩
    rw [mem_coset]
    obtain ⟨y,k,rfl⟩ := mem_coset.mp ((returned p e enough short ok x).mp h)
    exact ⟨_,Subgroup.mem_map_of_mem π k,(map_mul π _ _).symm⟩
  intro h
  obtain ⟨t,ht,rfl⟩ := mem_coset.mp h
  obtain ⟨x,hx,rfl⟩ := Subgroup.mem_map.mp ht
  exact ⟨g*x,(returned p e enough short ok _).mpr (mem_coset.mpr ⟨x,hx,rfl⟩),map_mul _ _ _⟩

end Batches
end QIso.Glue
