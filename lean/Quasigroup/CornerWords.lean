import Quasigroup.CornerBridge

/-! Realize the entire moving part of a word, without selecting a
path, expanding diagonal loops or keeping a new index for each prefix. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Corners
universe u v w
variable {I : Type v} [Fintype I] {R : Type u} [Ring R]
    {i j k : I} {x y a b : R} {m n : ℕ}

variable {B : Frame R I} {L : ℕ → AddSubgroup R}

inductive Word (L : ℕ → AddSubgroup R) : ℕ → R → Prop where
  | empty : Word L 0 1
  | step {n : ℕ} {x y : R} : x ∈ L 1 → Word L n y → Word L (n+1) (x*y)

theorem single (s : x ∈ L 1) : Word L 1 x := by
  simpa using Word.step s .empty

theorem letter (w : Word L 1 x) : x ∈ L 1 := by
  cases w with
  | step s t => cases t; simpa

theorem uncons (w : Word L (n+1) x) : ∃ a ∈ L 1, ∃ b, Word L n b ∧ x = a*b := by
  cases w
  exact ⟨_,by assumption,_,by assumption,rfl⟩

namespace Steps
variable (h : Steps B L)
include h

theorem expand (x : R) (q : y ∈ L 1) (z : R) (i j : I) :
    fixedTerm B x (y*z) i j = ∑ k, fixedTerm B x y i k * B.entry z k j := by
  have e := B.split (B.g i*x*B.o*y) (z*B.f j)
  have z' : B.g i*x*B.o*y*B.o = 0 := by rw [mul_assoc,mul_assoc,←mul_assoc B.o,h.zero y q,mul_zero]
  rw [z',zero_mul,zero_add] at e
  simpa only [fixedTerm,Frame.entry,mul_assoc] using e

theorem realize (pos : 0 < n) (w : Word L n x) (i j : I) :
    B.entry x i j ∈ block B L n := by
  induction n using Nat.strong_induction_on generalizing x i j with
  | h n ih =>
    match n with
    | 0 => omega
    | 1 => exact h.all x (letter w) i j
    | n+2 =>
      obtain ⟨a,p,c,v,rfl⟩ := uncons w
      obtain ⟨b,q,r,t,rfl⟩ := uncons v
      rw [B.product]
      apply (block B L _).add_mem
      · change fixedTerm B a (b*r) i j ∈ _
        by_cases z : n = 0
        · subst n
          cases t
          rw [mul_one]
          exact h.fixed p q i j
        rw [h.expand a q]
        apply summing
        intro k
        rw [show n+2 = 2+n by omega]
        exact h.multiply (h.fixed p q i k) (ih n (by omega) (by omega) t k j)
      apply summing
      intro k
      rw [show n+2 = 1+(n+1) by omega]
      exact h.multiply (h.all a p i k) (ih (n+1) (by omega) (by omega) (.step q t) k j)

end Steps
end QIso.Corners
