import Quasigroup.ScorePool

/-! Assemble the common observation from integer-valued digit signals and a single integer threshold. Only the spectral relation needs to be covered by graphs. -/
noncomputable section
set_option autoImplicit false
namespace QIso.Fourier.Score
open Finset
universe u v w t
variable {n : ℕ} [NeZero n]
open Shifts
open scoped ComplexConjugate
open scoped Classical
open Predictor
variable {G : Type u} [AddCommGroup G] [Fintype G] [Module (ZMod n) G]
  (g : G → ℤ) (q : G → ZMod n)
variable {b : ℕ} {C : Type v} [Fintype C] (F : C → G → ℤ)
variable {M : AddSubgroup (Form G)}
variable (O : Origin n M)
variable {Y : Type w} (e : Y ↪ (C → Bool)) (f : G → Y)
  {I : Type t} [Fintype I] [DecidableEq I]
  {bad : G → Prop} {r ε δ : ℝ}

def indicators (c : C) (x : G) : ℤ := if e (f x) c then 1 else 0

omit [Fintype C] [Fintype G] [Module (ZMod n) G] [AddCommGroup G] [NeZero n] in
theorem integer_signal (c : C) :
    complex (indicators e f c) = signal e f c := by
  funext x
  cases h : e (f x) c <;> simp [complex,indicators,signal,liftR,bit,digit,h]

omit [Fintype C] [Module (ZMod n) G] [NeZero n] [Fintype G] [AddCommGroup G] in
theorem bounded (c : C) : Small (complex (indicators e f c)) := by
  rw [integer_signal]
  exact small_lift (bit_range _)

include O in
theorem regular : Regular n M := by
  intro B i s
  let u : M := ⟨B,i⟩
  let d := Sym.scalar n B s
  apply d.scalar_iff.mp
  refine ⟨O.seed u,?_⟩
  intro x y
  have h := O.sound u s x y
  have h' : primitive n (defect (O.seed u) x y) = B y x := h
  have v : primitive n (d.form x y) = B y x := by rw [d.commute]; exact eval_row _ _
  have a := primitive_inj (h'.trans v.symm)
  rw [← a,defect]
  abel

def safe (b : ℕ) :=
  Clean (pool (indicators e f) O b : Set (Pair n G)) (slots M)

def family (h : safe O e f b) := generate (sub_valid (indicators e f) O b) h

theorem loss [Nonempty I] (p : 0 < b)
    (bounds : Bounds M bad r (1/(b:ℝ)) ε)
    (gr : Covered M bad (directions n (indicators e f) b))
    (few : Few I f) (nd : 0 ≤ δ)
    (slack : (Fintype.card I:ℝ)^3 * ε ≤ δ^(Fintype.card I^3)) (h : safe O e f b) :
    let π := (family O e f h).readout
    density (fun x => dictionary e f π (π x) ≠ f x) ≤ Fintype.card C*δ := by
  refine colours (sub_valid (indicators e f) O b) h e f (regular O) bounds ?_ ?_ few nd slack
  · intro c
    rw [← integer_signal]
    exact captured (indicators e f) p gr c
  intro c
  rw [← integer_signal]
  exact saves (indicators e f) O p c

end QIso.Fourier.Score

