import Quasigroup.QuadPredict

/-! Encode colors by any fixed injective binary code. The dictionary depends only on the observed tuple. An unused codeword can be decoded arbitrarily. -/
noncomputable section
set_option autoImplicit false
open scoped Classical ComplexConjugate
namespace QIso.Fourier
open Finset Shifts
universe u v w t
variable {G : Type u} [AddCommGroup G] [Fintype G]
  {H : Type v} [AddCommGroup H] [Fintype H]
  {n : ℕ} [NeZero n]
namespace Predictor
variable {A : Type v} [DecidableEq A] {C : Type w} [Fintype C] {Y : Type t}
  (e : Y ↪ (C → Bool)) (f : G → Y)

def digit (c : C) (x : G) := e (f x) c

def decode (y : Y) (s : C → Bool) : Y :=
  if u : ∃ b, e b = s then u.choose else y

omit [Fintype C] in
theorem recover (y z : Y) : decode e y (e z) = z := by
  have a : ∃ b, e b = e z := ⟨z,rfl⟩
  rw [decode,dif_pos a]
  exact e.injective a.choose_spec

def rounded (π : G → A) (u : G → Bool) (a : A) : Bool :=
  decide (1 - value π (bit u) a ≤ value π (bit u) a)

def dictionary (π : G → A) (a : A) :=
  decode e (f 0) (fun c => rounded π (digit e f c) a)

omit [Fintype C] in
theorem miss (π : G → A) (x : G) (h : dictionary e f π (π x) ≠ f x) :
    ∃ c, majority π (digit e f c) x ≠ digit e f c x := by
  by_contra! g
  have w : (fun c => rounded π (digit e f c) (π x)) = e (f x) := funext g
  apply h
  rw [dictionary,w,recover]

def errorBit (π : G → A) (u : G → Bool) (x : G) : ℝ :=
  if majority π u x ≠ u x then 1 else 0

theorem loss (π : G → A) {δ : ℝ} (h : ∀ c, mean (errorBit π (digit e f c)) ≤ δ) :
    density (fun x => dictionary e f π (π x) ≠ f x) ≤ Fintype.card C * δ := by
  have p : density (fun x => dictionary e f π (π x) ≠ f x) ≤
      mean (fun x => ∑ c, errorBit π (digit e f c) x) := by
    apply mean_le
    intro x
    have pos (c : C) (_ : c ∈ univ) : 0 ≤ errorBit π (digit e f c) x := by
      unfold errorBit
      split <;> norm_num
    dsimp only
    split
    next u =>
      obtain ⟨c,t⟩ := miss e f π x u
      exact (show (1:ℝ) = errorBit π (digit e f c) x by rw [errorBit,if_pos t]).le.trans
        (single_le_sum pos (mem_univ c))
    exact sum_nonneg pos
  rw [mean_sum] at p
  exact p.trans ((sum_le_sum (s := univ) (fun c _ => h c)).trans_eq (by simp))

end Predictor

end QIso.Fourier

