import Quasigroup.ConcentrateDual

/-! The only local exits needed for an intermediate set. For the subspace exit we retain stronger margins than the complete-table recursion requires. -/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise
namespace QIso.Concentration
open Finset Entropy
universe u v w i j t
variable {X : Type u} [AddCommGroup X] {Y : Type v} [AddCommGroup Y]
  {S : Finset X} {T : Finset Y} {e : X ≃+ Y}
  (c : Energy.carries e.toEquiv S T) (U : AddSubgroup X)
variable {p W g d k a : ℕ} {η ζ : ℝ}
open Forecast Shifts
variable [Fact p.Prime] [Module (ZMod p) X] [Module (ZMod p) Y]
variable {R V : (X ≃+ Y) → Prop}

def subImage (p : ℕ) [Fact p.Prime] [Module (ZMod p) X] [Module (ZMod p) Y]
    (e : X ≃+ Y) (L : Submodule (ZMod p) X) :=
  (Median.transport e L.toAddSubgroup).toZModSubmodule p

def Space (p d : ℕ) [Fact p.Prime] [Module (ZMod p) X] [Module (ZMod p) Y]
    (η ζ : ℝ) (R : X ≃+ Y → Prop) :=
  ∃ (L : Submodule (ZMod p) X) (M : Finset (Submodule (ZMod p) Y)),
    (2:ℝ)^(η*d/2) ≤ Nat.card L ∧
    (2:ℝ)^(η*d) ≤ L.toAddSubgroup.index ∧
    Energy.num M ≤ 2^(ζ*d^2/16) ∧
    ∀ e, R e → subImage p e L ∈ M

def Exit (p d : ℕ) [Fact p.Prime] [Module (ZMod p) X] [Module (ZMod p) Y]
    (η ζ : ℝ) (R : X ≃+ Y → Prop) :=
  Thinning.EitherExit p d η R ∨ Space p d η ζ R

theorem Exit.restrict (h : Exit p d η ζ R) (s : ∀ e, V e → R e) : Exit p d η ζ V := by
  rcases h with h | ⟨L,M,a,b,c,y⟩
  · exact Or.inl (h.restrict s)
  exact Or.inr ⟨L,M,a,b,c,fun e v => y e (s e v)⟩

variable {J : Type w} (H : Finset J) (A : AddSubgroup X) (B : J → AddSubgroup Y)

def pinned (e : X ≃+ Y) := ∃ j ∈ H, Median.transport e A = B j

theorem space (s : (2:ℝ)^(η*d/2) ≤ Nat.card A) (r : (2:ℝ)^(η*d) ≤ A.index)
    (b : Energy.num H ≤ 2^(ζ*d^2/16)) :
    Space p d η ζ (pinned H A B) := by
  refine ⟨A.toZModSubmodule p,H.image (fun j => (B j).toZModSubmodule p),s,r,
    (Nat.cast_le.mpr card_image_le).trans b,?_⟩
  rintro e ⟨j,y,z⟩
  exact mem_image.mpr ⟨j,y,congrArg (AddSubgroup.toZModSubmodule p) z.symm⟩

end QIso.Concentration

