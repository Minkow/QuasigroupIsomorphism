import Quasigroup.ObstructionSpace

/-! Descent of the right module to any quotient whose kernel kills
the layer. For a radical-power step take the ideal R/R^(i+1). -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Congruence.Layer
open MulOpposite
universe u
variable {R : Type u} [Ring R] [StarRing R] (L : Layer R)

variable (I : TwoSidedIdeal R)

omit [StarRing R] in
theorem scalar_reps : Function.Surjective I.ringCon.mk' := Quotient.mk''_surjective

def actBy (a : I.ringCon.Quotient) (q : L.space) : L.space :=
  L.right ((scalar_reps I a).choose) q

variable (kill : ∀ z ∈ L.J, ∀ t ∈ I, z*t = 0)

include kill in
theorem from_rep (a : R) (q : L.space) : L.actBy I (I.ringCon.mk' a) q = L.right a q :=
  L.annihilate I kill ((I.rel_iff _ _).mp
    (I.ringCon.eq.mp (scalar_reps I (I.ringCon.mk' a)).choose_spec)) q

def scalars (kill : ∀ z ∈ L.J, ∀ t ∈ I, z*t = 0) :
    Module (I.ringCon.Quotient)ᵐᵒᵖ L.space where
  smul a q := L.actBy I a.unop q
  one_smul q := by
    exact (L.from_rep I kill 1 q).trans (one_smul Rᵐᵒᵖ q)
  mul_smul a b q := by
    change L.actBy I (b.unop*a.unop) q = L.actBy I a.unop (L.actBy I b.unop q)
    obtain ⟨x,hx⟩ := scalar_reps I a.unop
    obtain ⟨y,hy⟩ := scalar_reps I b.unop
    rw [← hx,← hy,← map_mul,L.from_rep I kill,L.from_rep I kill,L.from_rep I kill,L.right_mul]
  smul_add a q t := L.right_add _ q t
  smul_zero a := by
    change (op (scalar_reps I a.unop).choose) • (0 : L.space) = 0
    rw [smul_zero]
  add_smul a b q := by
    change L.actBy I (a.unop+b.unop) q = L.actBy I a.unop q + L.actBy I b.unop q
    obtain ⟨x,hx⟩ := scalar_reps I a.unop
    obtain ⟨y,hy⟩ := scalar_reps I b.unop
    rw [← hx,← hy,← map_add,L.from_rep I kill,L.from_rep I kill,L.from_rep I kill,L.sum_right]
  zero_smul q := (L.from_rep I kill 0 q).trans (zero_smul Rᵐᵒᵖ q)

include kill in
theorem descend (a : R) (q : L.space) :
    letI := L.scalars I kill
    (op (I.ringCon.mk' a)) • q = L.right a q := L.from_rep I kill a q

end QIso.Congruence.Layer
