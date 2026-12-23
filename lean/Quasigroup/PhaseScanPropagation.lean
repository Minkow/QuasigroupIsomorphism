import Quasigroup.PhaseScanLabels

/-! Compatibility propagates to all decorated words. On a shorter generator list the orbit may shrink, which is all that the recursive enumeration needs. -/
set_option autoImplicit false
namespace QIso.PhaseScan
open Subgroup Short Shifts
universe u v w
variable {n m : ℕ} [NeZero n]
set_option maxHeartbeats 650000
variable {G : Type u} [Group G] {X : Type v} [MulAction G X]
    {S : List G} {L : List (ZMod n)} {x : X}
open Short

omit [NeZero n] in
theorem Compatible.word {f : X → ZMod n} (h : Compatible x S L f)
    (eq : S.length = L.length) {p : Mark G n} (e : p ∈ groupOf (marks S L)) :
    ∀ y ∈ orbit S x, f (p.1 • y) = p.2.toAdd + f y := by
  induction e using Subgroup.closure_induction with
  | mem p hp => exact h p hp
  | one =>
    intro y _
    change f ((1:G) • y) = 0 + f y
    rw [one_smul,zero_add]
  | mul p q _ hq hp' hq' =>
    intro y hy
    change f ((p.1*q.1) • y) = (p.2.toAdd+q.2.toAdd)+f y
    rw [mul_smul,hp' _ (step (moves eq hq) hy),hq' _ hy,add_assoc]
  | inv p hp ih =>
    intro y hy
    have z := ih (p.1⁻¹ • y) (step ((groupOf S).inv_mem (moves eq hp)) hy)
    rw [smul_inv_smul] at z
    change f (p.1⁻¹ • y) = -p.2.toAdd+f y
    exact (neg_add_eq_iff_eq_add.mpr z).symm

omit [NeZero n] in
theorem Fits.tail {g : G} {a : ZMod n} (h : Fits x (g::S) (a::L)) : Fits x S L := by
  obtain ⟨v,f,e⟩ := h
  exact ⟨Nat.succ.inj v,f,fun p hp y hy => e p (List.mem_cons_of_mem _ hp) y (enter hy)⟩

omit [NeZero n] in
theorem Fits.base (x : X) : Fits x ([] : List G) ([] : List (ZMod n)) :=
  ⟨rfl,0,by simp [Compatible,marks]⟩

end QIso.PhaseScan

