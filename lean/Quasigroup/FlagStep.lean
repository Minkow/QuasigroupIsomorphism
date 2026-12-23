import Quasigroup.QueryPlan
import Quasigroup.Cocycle

/-! Congruences for a cocycle modulo invariant additive subgroups.
The cost of a step is controlled only by the number of values taken
on the preceding homogeneous solution group. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Gluing
open Schreier
universe u v w
variable {G : Type u} [Group G] {M : Type v} [AddCommGroup M] [DistribMulAction G M]

def Bound (D E : AddSubgroup M) (b : ℕ) :=
  ∃ code : M → Fin b, ∀ x ∈ E, ∀ y ∈ E, code x = code y → x-y ∈ D

theorem encode {D E : AddSubgroup M} {b : ℕ} {X : Type w} [Finite X] (code : M → X)
    (price : Nat.card X ≤ b)
    (ok : ∀ x ∈ E, ∀ y ∈ E, code x = code y → x-y ∈ D) : Bound D E b := by
  letI := Fintype.ofFinite X
  rw [Nat.card_eq_fintype_card] at price
  let j := (Fintype.equivFin X).toEmbedding.trans (Fin.castLEEmb price)
  exact ⟨j ∘ code,fun x hx y hy e => ok x hx y hy (j.injective e)⟩

def InvariantUnder (G : Type u) [Group G] [DistribMulAction G M] (D : AddSubgroup M) :=
  ∀ g : G, ∀ x ∈ D, g • x ∈ D

namespace Patch
variable (P : Patch G M) {D E : AddSubgroup M}

theorem diff (g x : G) :
    P.error (g⁻¹*x) = g⁻¹ • (P.error x - P.error g) := by
  rw [P.cocycle,P.inverse,smul_sub,sub_eq_add_neg,add_comm]

def through (h : InvariantUnder G D) : Subgroup G where
  carrier := {x | P.error x ∈ D}
  one_mem' := by simp
  mul_mem' {a b} ha hb := by
    change P.error (a*b) ∈ D
    rw [P.cocycle]
    exact D.add_mem ha (h _ _ hb)
  inv_mem' {a} ha := by
    change P.error a⁻¹ ∈ D
    rw [P.inverse]
    exact D.neg_mem (h _ _ ha)

theorem offset (h : InvariantUnder G D) (g x : G) :
    g⁻¹*x ∈ P.through h ↔ P.error x - P.error g ∈ D := by
  change P.error (g⁻¹*x) ∈ D ↔ _
  rw [P.diff]
  exact ⟨fun t => by simpa only [smul_inv_smul] using h g _ t,h g⁻¹ _⟩

def congruence (h : InvariantUnder G D) (w : M) : Goal G where
  source := P.through h
  accepts g := P.error g - w ∈ D
  cosets g hg x := by
    rw [P.offset]
    constructor
    · intro hx
      simpa only [sub_sub_sub_cancel_right] using D.sub_mem hx hg
    intro hx
    simpa only [sub_add_sub_cancel] using D.add_mem hx hg

theorem smaller (hd : InvariantUnder G D) (he : InvariantUnder G E) {b : ℕ} (limit : Bound D E b) :
    Small (P.through he) (P.through hd) b := by
  obtain ⟨f,hf⟩ := limit
  refine by_values (f ∘ P.error) (by rw [Nat.card_fin]) ?_
  intro x hx y hy eq
  exact (P.offset hd y x).mpr (hf _ hx _ hy eq)

end Patch
end QIso.Gluing
