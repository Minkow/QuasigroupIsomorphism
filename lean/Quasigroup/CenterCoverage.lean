import Quasigroup.CenterSteps

/-! Every nonzero product contains at least one coordinate, and
each coordinate occurs in exactly one product at each stage. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.CentralSplit
open Module CommutativeScan
universe u v w t
variable (F : Type u) [Field F] [Finite F] {C : Type v} [CommRing C] [Algebra F C]

variable {I : Type w} {K : I → Type t} [∀ i, Field (K i)] (π : ∀ i, C →+* K i)

theorem recover (a : C) (x : fixed F C) (c : F) (i : I)
    (h : π i (a * mark F x c) = 1) : π i a = 1 ∧ label F (π i) x = c := by
  rw [map_mul,indicator] at h
  split at h
  · rename_i e
    exact ⟨(mul_one _).symm.trans h,e⟩
  rw [mul_zero] at h
  exact (zero_ne_one h).elim

theorem unique (i : I) {l : List (fixed F C)} {z y : C}
    (hz : z ∈ pieces F l) (hy : y ∈ pieces F l) (a : π i z = 1) (b : π i y = 1) : z = y := by
  induction l generalizing z y with
  | nil => exact ((nil F).mp hz).2.trans ((nil F).mp hy).2.symm
  | cons x l ih =>
    obtain ⟨_,w,hw,c,rfl⟩ := (cons F x l).mp hz
    obtain ⟨_,v,hv,d,rfl⟩ := (cons F x l).mp hy
    obtain ⟨t,k⟩ := recover F π _ _ _ _ a
    obtain ⟨s,r⟩ := recover F π _ _ _ _ b
    rw [ih hw hv t s,← k,← r]

theorem agree (i j : I) {l : List (fixed F C)} {z : C}
    (hz : z ∈ pieces F l) (a : π i z = 1) (b : π j z = 1) :
    ∀ x ∈ l, label F (π i) x = label F (π j) x := by
  induction l generalizing z with
  | nil => simp
  | cons x l ih =>
    obtain ⟨_,w,hw,c,rfl⟩ := (cons F x l).mp hz
    obtain ⟨t,k⟩ := recover F π _ _ _ _ a
    obtain ⟨s,r⟩ := recover F π _ _ _ _ b
    intro y hy
    rcases List.mem_cons.mp hy with rfl|mem
    · exact k.trans r.symm
    exact ih hw t s y mem

def Detects := ∀ x : C, (∀ i, π i x = 0) → x = 0

theorem found (sep : Detects π) {l : List (fixed F C)} {z : C} (hz : z ∈ pieces F l) :
    ∃ i, π i z = 1 := by
  by_contra! n
  apply survives F hz
  exact sep z (fun i => Classical.byContradiction (fun h => n i (binary F π hz i h)))

theorem count [Finite I] (sep : Detects π) (l : List (fixed F C)) :
    (pieces F l).card ≤ Nat.card I := by
  let f (e : ↥(pieces F l)) := (found F π sep e.property).choose
  have inj : Function.Injective f := by
    intro a b h
    have t : π (f a) a.val = 1 := (found F π sep a.property).choose_spec
    have u : π (f b) b.val = 1 := (found F π sep b.property).choose_spec
    rw [h] at t
    exact Subtype.ext (unique F π _ a.property b.property t u)
  simpa only [Nat.card_eq_fintype_card (α := ↥(pieces F l)),Fintype.card_coe] using
    Nat.card_le_card_of_injective _ inj

end QIso.CentralSplit
