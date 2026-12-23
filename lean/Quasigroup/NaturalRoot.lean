import Quasigroup.NaturalAction

/-! An injective matrix homomorphism containing the elementary transvections supplies every root needed for a linear component. Only one input slot is moved at a time. -/
noncomputable section
set_option autoImplicit false
open scoped Classical Matrix
namespace QIso.Twins.Natural
open Matrix Parabolic Parabolic.Side Signed Detection Tensor Moving
universe v u t j
variable {G : Type u} [Group G] {I K : Type v} [Field K] [Fintype I] [DecidableEq I]
  {p m : ℕ} [Fact p.Prime] (ρ : G →* Matrix I I K)

def Full : Prop := ∀ i j : I, i ≠ j → ∀ x : K, ∃ g, ρ g = transvection i j x

theorem faithful (h : Function.Injective ρ) :
    letI := doubled ρ
    Distinguishes (⊤ : Subgroup G) (V I K) := by
  letI := doubled ρ
  intro g _ e
  apply h
  rw [map_one]
  apply ext_of_mulVec_single
  intro i
  rw [one_mulVec]
  exact congrArg Prod.fst (e (Pi.single i 1,0))

theorem reverse {g : G} {i j : I} (n : i ≠ j) {x : K} (e : ρ g = transvection i j x) :
    (ρ g⁻¹)ᵀ = transvection j i (-x) := by
  have h : ρ g⁻¹ = transvection i j (-x) := by
    calc
      _ = ρ g⁻¹ * (ρ g * transvection i j (-x)) := by
        rw [e,transvection_mul_transvection_same _ _ n,add_neg_cancel,transvection_zero,
          Matrix.mul_one]
      _ = _ := by rw [←Matrix.mul_assoc,←map_mul,_root_.inv_mul_cancel,map_one,Matrix.one_mul]
  rw [h,transvection,transpose_add,transpose_one,transpose_single]; rfl

theorem available (u : Full ρ) : letI := doubled ρ
    Levi (shape K) I G := by
  letI := doubled ρ
  rw [levi_iff]
  intro i j n x
  obtain ⟨g,e⟩ := u i j n x
  refine ⟨g,AddMonoidHom.ext fun v => ?_⟩
  change (ρ g *ᵥ v.1,(ρ g⁻¹)ᵀ *ᵥ v.2) =
    (pos.vec (shape K) i j x v.1,neg.vec (shape K) i j x v.2)
  rw [e,reverse ρ n e,vec_matrix,vec_matrix]
  rfl

theorem all_roots (h : Function.Injective ρ) (u : Full ρ) :
    letI := doubled ρ
    HasRoots (⟨⊤,inferInstance,faithful ρ h,isometry ρ⟩ : Component (shape K) I G)
      false Set.univ := by
  letI := doubled ρ
  intro d e a i _ j _ n x
  rw [a.resolve_left Bool.false_ne_true]
  obtain ⟨g,z⟩ := available ρ u d i j n (weight (shape K) (opp d) x)
  rw [step,weight_invol] at z
  exact ⟨g,trivial,z⟩

end QIso.Twins.Natural
