import Quasigroup.ThinningNames

/-! An image menu may constrain the primal or the dual action. At a crossing the replayed unary sets inherit the original transporter. -/
set_option autoImplicit false
namespace QIso.Thinning
open Finset Energy
universe u v w t
variable {X : Type u} [AddCommGroup X] [DecidableEq X] [Fintype X]
  {Y : Type v} [AddCommGroup Y] [DecidableEq Y] [Fintype Y]
  (A : Finset X) {B : Finset Y} {p W l d a b : ℕ} {η : ℝ}
variable {J : Type w} (H : Finset J) (D : J → Finset Y)
open Forecast
variable [Fact p.Prime] [Module (ZMod p) X] [Module (ZMod p) Y]
  (L : List (X →+ ZMod p)) (M : List (Y →+ ZMod p))
  (full : ∀ y, y ∈ L) (other : ∀ y, y ∈ M)
  (inv : 1 ≤ η*W) (w : 0 < W) (v : 1 ≤ l)
  (old : H.card ≤ 2^(d*l)) (small : Fintype.card Y ≤ 2^d)

def dualRelated (p : ℕ) (R : X ≃+ Y → Prop) (f : (X →+ ZMod p) ≃+ (Y →+ ZMod p)) :=
  ∃ e, R e ∧ dualMap p e = f

def EitherExit (p d : ℕ) [Fact p.Prime] [Module (ZMod p) X] [Module (ZMod p) Y]
    (η : ℝ) (R : X ≃+ Y → Prop) :=
  Images p d η R ∨ Images p d η (dualRelated p R)

omit [DecidableEq X] [Fintype X] [DecidableEq Y] [Fintype Y] in
theorem EitherExit.restrict {R U : X ≃+ Y → Prop}
    (h : EitherExit p d η R) (s : ∀ e, U e → R e) : EitherExit p d η U := by
  rcases h with h|h
  · exact Or.inl (Thinning.restrict h s)
  refine Or.inr (Thinning.restrict h ?_)
  rintro _ ⟨e,v,rfl⟩
  exact ⟨e,s e v,rfl⟩

def Remainder (l d : ℕ) (η : ℝ) (path : List X) (R : X ≃+ Y → Prop) :=
  Middle η d (follow A path) ∧
  (names H Y path.length).card ≤ 2^(d*(l+path.length)) ∧
  ∀ e, R e → Related (names H Y path.length) (follow A path) (next D) e

theorem Remainder.restrict {R U : X ≃+ Y → Prop} {path : List X}
    (h : Remainder A H D l d η path R) (s : ∀ e, U e → R e) :
    Remainder A H D l d η path U :=
  ⟨h.1,h.2.1,fun e u => h.2.2 e (s e u)⟩

include full other inv w v old small in
theorem output {gas : ℕ} {path : List X} {flag : Kind}
    (fit : (l+gas+1)*W^10 ≤ d) (ok : Complete A L W l d gas η path flag) :
    EitherExit p d η (Related H A D) ∨
      flag = .middle ∧ Remainder A H D l d η path (Related H A D) := by
  have a := names_cost H path.length old small
  have b := related_path A H D path
  have y := ok.1
  have u := ok.2
  have f := (Nat.mul_le_mul_right (W^10) (show l+path.length+1 ≤ l+gas+1 by omega)).trans fit
  cases flag with
  | primal =>
    exact Or.inl (Or.inl (Thinning.restrict
      (short _ (next D) inv w (by omega) f a u.2 u.1) b))
  | spectral =>
    refine Or.inl (Or.inr (Thinning.restrict
      (short _ (fun j => rows (next D j) M) inv w (by omega) f a u.2 u.1) ?_))
    rintro _ ⟨e,z,rfl⟩
    obtain ⟨j,t,c⟩ := b e z
    exact ⟨j,t,change _ L e c M full other⟩
  | middle =>
    exact Or.inr ⟨rfl,u,a,b⟩

end QIso.Thinning

