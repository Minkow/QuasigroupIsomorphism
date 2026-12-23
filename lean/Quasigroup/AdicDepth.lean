import Quasigroup.FlagInheritance
import Quasigroup.WordSection

/-! The filtration on a section is the image of the ambient
filtration. Intersect with the domain before taking the quotient. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Adic
open Tensor Gluing
universe u v w r
variable {G : Type u} [Group G] {I : Type w}
    {X : Type v} [AddCommGroup X] {Y : Type r} [AddCommGroup Y]
    {p n e j : ℕ}

def depth (X : Type v) [AddCommGroup X] (p j : ℕ) : AddSubgroup X where
  carrier := {x | ∃ y, p^j • y = x}
  zero_mem' := ⟨0,smul_zero _⟩
  add_mem' := by
    rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩
    exact ⟨x+y,smul_add ..⟩
  neg_mem' := by
    rintro _ ⟨x,rfl⟩
    exact ⟨-x,smul_neg ..⟩

theorem start (X : Type v) [AddCommGroup X] (p : ℕ) : depth X p 0 = ⊤ := by
  apply top_unique
  exact fun x _ => ⟨x,by rw [pow_zero,one_smul]⟩

theorem end_at (kill : ∀ x : X, p^e • x = 0) : depth X p e = ⊥ := by
  apply bot_unique
  rintro _ ⟨x,rfl⟩
  exact AddSubgroup.mem_bot.mpr (kill x)

theorem step (X : Type v) [AddCommGroup X] (p j : ℕ) : depth X p (j+1) ≤ depth X p j := by
  rintro _ ⟨x,rfl⟩
  exact ⟨p • x,by rw [pow_succ,mul_smul]⟩

variable [DistribMulAction G X] [DistribMulAction G Y]

theorem stable (G : Type u) [Group G] (X : Type v) [AddCommGroup X] [DistribMulAction G X]
    (p j : ℕ) : InvariantUnder G (depth X p j) := by
  rintro g _ ⟨x,rfl⟩
  exact ⟨g • x,(map_nsmul (DistribMulAction.toAddMonoidHom X g) _ _).symm⟩

variable (R : Section G X Y) (p j : ℕ)
abbrev cut := R.image (depth X p j)

theorem invariant : InvariantUnder G (cut R p j) := R.image_stable (stable G X p j)
theorem descends : cut R p (j+1) ≤ cut R p j := R.image_mono (step ..)
theorem begins : cut R p 0 = ⊤ := by rw [cut,start,R.image_top]

theorem ends (kill : ∀ x : X, p^e • x = 0) : cut R p e = ⊥ := by
  rw [cut,end_at kill,R.image_bot]

abbrev Layer := Section.Layer (cut R p (j+1)) (cut R p j)

def layerAct : DistribMulAction G (Layer R p j) :=
  Section.layerAct (invariant R p (j+1)) (invariant R p j)

def toLayer : letI := layerAct R p j; Section G Y (Layer R p j) :=
  letI := layerAct R p j
  Section.layer (invariant R p (j+1)) (invariant R p j)

theorem inherits {s : I → G} {L : List I} (zero : wordAct Y s L = 0) :
    letI := layerAct R p j; wordAct (Layer R p j) s L = 0 := by
  letI := layerAct R p j
  exact (toLayer R p j).word_zero zero

end QIso.Adic
