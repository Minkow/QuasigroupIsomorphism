import Quasigroup.CornerWords

/-! If two consecutive degrees are small, every sufficiently long
word vanishes. Only three available moving coordinates are used. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Corners
universe u v w
variable {I : Type v} [Fintype I] {R : Type u} [Ring R]
    {i j k : I} {x y a b : R} {m n : ℕ}

variable {B : Frame R I} {L : ℕ → AddSubgroup R}

def Quiet (B : Frame R I) (L : ℕ → AddSubgroup R) (n : ℕ) : Prop :=
  ∀ x ∈ L n, ∀ i j, i ≠ j → B.entry x i j = 0

theorem unsnoc (w : Word L (n+1) x) : ∃ a, Word L n a ∧ ∃ b ∈ L 1, x = a*b := by
  induction n generalizing x with
  | zero => exact ⟨1,.empty,x,letter w,(one_mul _).symm⟩
  | succ n ih =>
    obtain ⟨a,s,b,t,rfl⟩ := uncons w
    obtain ⟨c,h,d,q,rfl⟩ := ih t
    exact ⟨_,.step s h,d,q,(mul_assoc ..).symm⟩

theorem trail (w : Word L m x) (nz : x ≠ 0) (le : n ≤ m) :
    ∃ y, Word L n y ∧ y ≠ 0 := by
  induction m generalizing x with
  | zero =>
    have : n = 0 := by omega
    exact this.symm ▸ (show ∃ y, Word L 0 y ∧ y ≠ 0 from ⟨x,w,nz⟩)
  | succ m ih =>
    rcases eq_or_lt_of_le le with rfl | k
    · exact ⟨x,w,nz⟩
    obtain ⟨a,_,b,t,rfl⟩ := uncons w
    exact ih t (fun e => nz (by rw [e,mul_zero])) (by omega)

namespace Steps
variable (h : Steps B L)
include h

theorem rest (pos : 0 < n) (s : Quiet B L n) (w : Word L n x) (j : I) :
    x*B.f j = B.o*(x*B.f j) := by
  have z (i : I) : B.g i * (x * B.f j) = 0 := by
    obtain ⟨k,d,_⟩ := B.fresh i j
    obtain ⟨v,m,e⟩ := obtain_at (h.realize pos w i j) d
    rw [←mul_assoc]
    exact e.symm.trans (s _ m _ _ d)
  exact (B.from_rows _).trans (by simp only [z,mul_zero,Finset.sum_const_zero,add_zero])

theorem vanished (pos : 0 < n) (s : Quiet B L n) (t : Quiet B L (n+1))
    (w : Word L (n+1) x) (j : I) : x*B.f j = 0 := by
  obtain ⟨a,p,b,q,rfl⟩ := uncons w
  refine (h.rest (by omega) t (.step p q) j).trans ?_
  rw [mul_assoc a,h.rest pos s q,←mul_assoc B.o,←mul_assoc,h.zero _ p,zero_mul]

theorem gap (pos : 0 < n) (s : Quiet B L n) (t : Quiet B L (n+1))
    (w : Word L (n+2) x) : x = 0 := by
  apply B.no_col
  · obtain ⟨a,p,b,q,rfl⟩ := unsnoc w
    rw [mul_assoc,B.split a (b*B.o),mul_assoc a B.o,←mul_assoc B.o,h.zero _ q,mul_zero]
    simp [h.vanished pos s t p]
  intro i
  obtain ⟨a,p,b,q,rfl⟩ := uncons w
  rw [mul_assoc,h.vanished pos s t q,mul_zero]

end Steps
end QIso.Corners
