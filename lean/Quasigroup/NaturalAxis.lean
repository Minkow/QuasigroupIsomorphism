import Quasigroup.NaturalRoot

/-! The doubled matrix representation gives the signed axis required by a tensor leaf. It feeds both a natural slot and a dual slot by projecting to the chosen half. -/
noncomputable section
set_option autoImplicit false
open scoped Classical Matrix
namespace QIso.Twins.Natural
open Matrix Parabolic Parabolic.Side Signed Detection Tensor Moving
universe v u t j
variable {G : Type u} [Group G] {I K : Type v} [Field K] [Fintype I] [DecidableEq I]
  {p m : ℕ} [Fact p.Prime] (ρ : G →* Matrix I I K)

variable [Finite K] [Module (ZMod p) K] [CharP K p]
  (faith : Function.Injective ρ) (full : Full ρ)
  (many : 15 ≤ Fintype.card I) (size : halfRank p I K ≤ m)

def axis : Axis.{u,v} p G m where
  I := I
  K := K
  action := doubled ρ
  shape := shape K
  form := false
  faithful := faithful ρ faith
  iso := isometry ρ
  roots := all_roots ρ faith full
  half _ := halves ρ
  size := many
  bound := size

variable {X : Type t} [AddCommGroup X] [Module (ZMod p) X]
  (σ : G →* AddAut X) (e : (I → K) ≃+ X)

def positive (law : ∀ g v, e (ρ g *ᵥ v) = σ g (e v)) :
    Slot (axis ρ faith full many size) σ where
  E := ⊥
  fixed a x m := by rw [show x = 0 from m,map_zero]
  fn := e.toAddMonoidHom.comp (AddMonoidHom.fst _ _)
  cover x := ⟨(e.symm x,0),congrArg (Submodule.mkQ (⊥ : Submodule (ZMod p) X))
    (e.apply_symm_apply x)⟩
  law g z := congrArg (Submodule.mkQ (⊥ : Submodule (ZMod p) X)) (law g z.1)

def negative (law : ∀ g v, e ((ρ g⁻¹)ᵀ *ᵥ v) = σ g (e v)) :
    Slot (axis ρ faith full many size) σ where
  E := ⊥
  fixed a x m := by rw [show x = 0 from m,map_zero]
  fn := e.toAddMonoidHom.comp (AddMonoidHom.snd _ _)
  cover x := ⟨(0,e.symm x),congrArg (Submodule.mkQ (⊥ : Submodule (ZMod p) X))
    (e.apply_symm_apply x)⟩
  law g z := congrArg (Submodule.mkQ (⊥ : Submodule (ZMod p) X)) (law g z.2)

end QIso.Twins.Natural
