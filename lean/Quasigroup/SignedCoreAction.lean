import Quasigroup.SignedRecover

/-! Conversely every permitted isometry acts on the doubled space by
an element of the protected frame group. This accounts for both directions. -/
noncomputable section
set_option autoImplicit false
open scoped Classical TensorProduct
namespace QIso.Signed
open Parabolic Parabolic.Side Detection Tensor
universe u v w r l i j t m
variable {K : Type u} [Field K] {I : Type v} [DecidableEq I]
  {s : Shape K} {i j k a b c : I} {d e f : Side} {x y : K}

variable [Fintype I]

variable {G : Type w} [Group G] [DistribMulAction G (V I K)]


open Module Congruence Congruence.Pairing
variable {p : ℕ} [Fact p.Prime] [Module (ZMod p) K] [Finite K]
  {ψ : K →+ ZMod p} {form : Bool}
  {X : Type r} [AddCommGroup X] [Module (ZMod p) X]

variable [CharP K p]

set_option synthInstance.maxHeartbeats 120000
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 600000
open scoped CoreGroup
variable {F : Component s I G} {g : G}

omit [Finite K] [DecidableEq I] [Fintype I] in
theorem lane_smul (half : form = false → ∀ d, Preserves K I d g)
    (a : Lane form) (z : Block I K) : lane I K a (g • z) = g • lane I K a z := by
  rcases a with u|t
  · cases u <;> rfl
  have no : form = false := by
    cases form
    · rfl
    exact Fin.elim0 t
  exact half no pos z.1

theorem in_core (iso : Isometry s I g) (half : form = false → ∀ d, Preserves K I d g) :
    action p G (Block I K) g ∈ (coreFrame p s I form).group := by
  refine ⟨⟨?_,?_⟩,fun j => Fin.elim0 j⟩
  · intro x y
    let ψ := (SmallIndex.coordinate p K).choose
    change ψ (s.form (g • x.1) (g • y.2)) + ψ (s.form (g • y.1) (g • x.2)) =
      ψ (s.form x.1 y.2) + ψ (s.form y.1 x.2)
    rw [iso,iso]
  rintro ⟨a,j⟩ x y
  change scalar p K j (s.form x.1 (lane I K a y)) =
    scalar p K j (s.form (g • x.1) (lane I K a (g • y)))
  rw [lane_smul half,iso]

theorem Component.core (top : F.region form Set.univ = ⊤) (g : G) :
    action p G (Block I K) g ∈ (coreFrame p s I form).group :=
  in_core (F.iso g) (F.regular (Component.exhaustive top g)).half

def fullCore (p : ℕ) [Fact p.Prime] {K : Type u} [Field K] [Module (ZMod p) K]
    [Finite K] [CharP K p] (s : Shape K) (I : Type v) [Fintype I] [DecidableEq I]
    (form : Bool) : Component s I (CoreGroup p s I form) where
  D := ⊤
  normal := inferInstance
  iso := CoreGroup.iso
  inj g _ h := by
    apply Subtype.ext
    apply Units.ext
    apply LinearMap.ext
    intro z
    change g.run z = z
    rw [g.run_eq,h,h]

end QIso.Signed
