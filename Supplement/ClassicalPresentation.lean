import Supplement.NaturalPerfect
import Quasigroup.WittObstruction

/-!
# From the full classical groups to the natural-action interface
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement
open Module Subgroup Clifford Sesqui Polar
universe v
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
  {J : Subgroup (V ≃ₗ[K] V)}

theorem trace_one (τ : K ≃+* K) (nonid : ∃ c, τ c ≠ c) (inv : ∀ c, τ (τ c) = c) :
    ∃ a : K, a + τ a = 1 := by
  obtain ⟨c,h⟩ := nonid
  refine ⟨c / (c - τ c),?_⟩
  rw [map_div₀,map_sub,inv,←neg_sub c (τ c),div_neg,←sub_eq_add_neg,
    ←sub_div,div_self (sub_ne_zero.mpr h.symm)]

def plainForm [Nontrivial V] (B : Form K V)
    (adj : ∀ x, ∃ t, B x x + t - (Symmetry.structureOf B).star t = 0) :
    Model K V where
    s := Symmetry.structureOf B
    B := B
    q := 0
    marked := false
    twist := rfl
    sign := (neg_neg _).symm
    plain _ := ⟨rfl,adj⟩
    extra e := by contradiction

theorem plain_model [Nontrivial V] (B : Form K V)
    (adj : ∀ x, ∃ t, B x x + t - (Symmetry.structureOf B).star t = 0) :
    ∃ O : Model K V, B.iso = fullGroup O :=
  ⟨plainForm B adj,(Forms.plain_group (plainForm B adj) rfl).symm⟩

theorem unitary_adjust [Nontrivial V] (B : Form K V) (n : ∃ c, B.σ c ≠ c)
    (i : ∀ c, B.σ (B.σ c) = c) (u : B.ε = 1) (x : V) :
    ∃ t, B x x + t - (Symmetry.structureOf B).star t = 0 := by
  obtain ⟨a,ha⟩ := trace_one B.σ n i
  have t : B.σ (B x x) = B x x := by
    have e := B.swap x x
    rw [u,one_mul] at e
    exact e.symm
  refine ⟨-(a * B x x),?_⟩
  change B x x + -(a * B x x) - -B.ε * B.σ (-(a * B x x)) = 0
  rw [u,map_neg,map_mul,t]
  linear_combination -(B x x) * ha

theorem Classical.presentation [Nontrivial V] (h : Classical K V J) :
    J = ⊤ ∨ ∃ O : Model K V, J = fullGroup O := by
  cases h with
  | linear => exact Or.inl rfl
  | symplectic B _ alt =>
    exact Or.inr (plain_model B (fun x => ⟨0,by simp [alt x]⟩))
  | unitary B n i u =>
    exact Or.inr (plain_model B (unitary_adjust B n i u))
  | orthogonal B q d =>
    let O := Symmetry.refined B q d.homogeneous d.polar
    exact Or.inr ⟨O,(Forms.marked_group O rfl).2.symm⟩

theorem Classical.natural [Finite K] [Finite V] (h : Classical K V J)
    (big : 11 ≤ finrank K V) : Natural (⁅J,J⁆ : Subgroup _) := by
  letI : FiniteDimensional K V := Module.Finite.of_finite
  letI : Nontrivial V := finrank_pos_iff.mp (show 0 < finrank K V by omega)
  rcases h.presentation with e|⟨O,e⟩
  · rw [e]
    exact Or.inl (special_derived (by omega))
  rw [e]
  exact Or.inr ⟨O,rfl⟩

end QIso.Supplement
