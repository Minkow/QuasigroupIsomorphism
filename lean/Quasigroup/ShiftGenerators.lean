import Quasigroup.CrossReturn

/-! A spanning family of the nullspace generates all pure legal
shifts. This uses the prime field. Over an extension field a vector
space basis need not generate the additive group. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Glue.Active
open Gluing
universe u v w t s
variable {I : Type u} {J : Type w} {strip : J → Finset I} {p : ℕ} [Fact p.Prime]
    {G : Type t} [Group G] {B : Type s} [Group B] {π : G →* B}
    {E : I → Type v} [∀ i, AddCommGroup (E i)] [∀ i, Module (ZMod p) (E i)]
    {N : Kernel E π} {L : Rows (ZMod p) E strip}

namespace Kernel
variable (N : Kernel E π)

def pre (H : Subgroup G) : AddSubgroup (Space E) where
  carrier := {x | N.shift x ∈ H}
  zero_mem' := by rw [Set.mem_setOf_eq,N.zero]; exact H.one_mem
  add_mem' := fun {x y} hx hy => by
    change N.shift (x+y) ∈ H
    rw [N.add]
    exact H.mul_mem hx hy
  neg_mem' := fun {x} hx => by
    change N.shift (-x) ∈ H
    rw [N.neg]
    exact H.inv_mem hx

theorem generate (X : Set (Space E)) :
    N.shift '' (Submodule.span (ZMod p) X : Set (Space E)) ⊆ Subgroup.closure (N.shift '' X) := by
  let A := AddSubgroup.toZModSubmodule p (N.pre (Subgroup.closure (N.shift '' X)))
  have le : Submodule.span (ZMod p) X ≤ A := Submodule.span_le.mpr
    (fun x hx => Subgroup.subset_closure (Set.mem_image_of_mem _ hx))
  rintro _ ⟨x,hx,rfl⟩
  exact le hx

end Kernel

namespace Laws
variable (U : Laws N L)

def exactGroup : Subgroup G := by
  letI := U.act
  exact U.patch.homogeneous

theorem mem_exact (g : G) : g ∈ U.exactGroup ↔ U.err g = 0 := by
  letI := U.act
  change U.patch.error g = 0 ↔ _
  rw [U.patch_err]

theorem legal_shift (x : Space E) :
    N.shift x ∈ U.exactGroup ↔ x ∈ LinearMap.ker L.boundary := by
  rw [U.mem_exact,U.minus,neg_eq_zero,LinearMap.mem_ker]

theorem shift_generators (X : Set (Space E)) (spans : Submodule.span (ZMod p) X =
    LinearMap.ker L.boundary) :
    Subgroup.closure (N.shift '' X) = U.exactGroup ⊓ π.ker := by
  apply le_antisymm
  · apply (Subgroup.closure_le _).mpr
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨(U.legal_shift x).mpr (by rw [← spans]; exact Submodule.subset_span hx),
      MonoidHom.mem_ker.mpr (N.projected x)⟩
  intro g h
  obtain ⟨x,rfl⟩ := (N.range g).mp (MonoidHom.mem_ker.mp h.2)
  have hx := (U.legal_shift x).mp h.1
  rw [← spans] at hx
  exact N.generate (p := p) X ⟨x,hx,rfl⟩

theorem generators (A : Set G) (legal : ∀ g ∈ A, ∀ j, U.ok g j)
    (covers : Subgroup.closure (π '' A) = U.exactGroup.map π)
    (X : Set (Space E)) (spans : Submodule.span (ZMod p) X = LinearMap.ker L.boundary) :
    Subgroup.closure (A ∪ N.shift '' X) = U.exactGroup :=
  generate_lifts π U.exactGroup A _ (fun g h =>
    (U.mem_exact _).mpr ((U.all _).mp (legal g h))) covers (U.shift_generators X spans)

end Laws

theorem Comparison.full {U : Laws N L} (C : Comparison U)
    {r : G} (hr : ∀ j, C.allowed r j) (g : G) :
    (∀ j, C.allowed g j) ↔ g ∈ coset r U.exactGroup := by
  rw [C.coset_iff hr,U.all,← U.mem_exact]
  rfl

end QIso.Glue.Active
