import Quasigroup.MarkerLayer
import Quasigroup.FlagInheritance
import Quasigroup.DescentCost

/-! Each nonzero H-invariant space can be reduced in one step.
Take a p-group moving a vector or, if there is none, a single
coordinate of a trivial module. No augmentation flag is needed. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Moving
open Gluing Module
universe u v w i
variable {p : ℕ} [Fact p.Prime] {G : Type u} [Group G]
  {V : Type v} [AddCommGroup V] [Module (ZMod p) V] [DistribMulAction G V]

variable {b : ℕ} {E : AddSubgroup V}
variable {H P : Subgroup G} {s : G}

variable {I : Type i} {U : I → Subgroup G} {a : I → G}

theorem resting (cover : H ≤ iSup U)
    (still : ∀ i, ∀ u : U i, ∀ x ∈ E, u • x = x) (h : H) (x : V) (hx : x ∈ E) :
    h • x = x := by
  have t : iSup U ≤ stabilizes x := iSup_le fun i u hu => still i ⟨u,hu⟩ _ hx
  exact t (cover h.property)

variable [Finite V] [Finite G] (T : ∀ i, Marker p H (U i) (a i))
    (fixed : ∀ i, FixedImage H (a i) V)
    (cover : H ≤ iSup U)
    (cost : p ≤ b) (cap : ∀ i, Nat.card (U i) ≤ b)
include T cover fixed cost cap

theorem reduction (stable : InvariantUnder H E) (nonzero : E ≠ ⊥) :
    Layer H b E := by
  by_cases h : ∃ i, ∃ (u : U i) (x : V), x ∈ E ∧ u • x ≠ x
  · obtain ⟨i,t⟩ := h
    exact (T i).layer (fixed i) cost (cap i) stable t
  push Not at h
  have e : ∃ x ∈ E, x ≠ 0 := by
    by_contra! t
    exact nonzero (eq_bot_iff.mpr fun x hx => AddSubgroup.mem_bot.mpr (t x hx))
  obtain ⟨x,hx,ne⟩ := e
  obtain ⟨f,t⟩ := separate p ne
  exact scalar f stable ⟨x,hx,t⟩
    (fun g y hy => congrArg f (resting cover h g y hy)) cost

theorem linear_flag :
    ∃ n ≤ finrank (ZMod p) V, Stages H b (⊥ : AddSubgroup V) ⊤ n :=
  flag p (fun _ => reduction T fixed cover cost cap)

open Tensor Short

theorem linear_subquotient {M : Type w} [AddCommGroup M] [DistribMulAction H M]
    (R : Section H V M) (K : Subgroup H) :
    ∃ n ≤ finrank (ZMod p) V, Stages K b (⊥ : AddSubgroup M) ⊤ n := by
  obtain ⟨n,h,d⟩ := linear_flag T fixed cover cost cap
  exact ⟨n,h,Section.stages_subgroup K (R.flag d)⟩

def solve_linear {M : Type w} [AddCommGroup M] [DistribMulAction H M]
    (R : Section H V M) (K : Subgroup H) (c : Patch K M) (v : M) (S : List K)
    (gen : groupOf S = ⊤) : c.Solution v := by
  let a := linear_subquotient T fixed cover cost cap R K
  exact (c.program v a.choose_spec.2).solve S gen

end QIso.Moving
