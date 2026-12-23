import Quasigroup.ThinningCompare

/-! An executable thinning path. The only auxiliary input lists enumerate vectors and linear functionals. Each new entry recorded on a path is one translation. -/
set_option autoImplicit false
namespace QIso.Thinning
open Finset Energy
universe u v w t
variable {X : Type u} [AddCommGroup X] [DecidableEq X] [Fintype X]
  {Y : Type v} [AddCommGroup Y] [DecidableEq Y] [Fintype Y]
  (A : Finset X) {B : Finset Y} {p W l d a b : ℕ} {η : ℝ}
variable [Fact p.Prime] (L : List (X →+ ZMod p)) (xs : List X)

inductive Kind
  | primal | spectral | middle
deriving DecidableEq, Repr

def follow (A : Finset X) : List X → Finset X
  | [] => A
  | h::path => follow (cut A h) path

def walk (a b W : ℕ) (l gas : ℕ) (A : Finset X) : Option (List X × Kind) :=
  if tiny A a b then some ([],.primal)
  else if cross A a b then some ([],.middle)
  else if p^(W*l) ≤ (rows A L).card then some ([],.spectral)
  else match gas with
    | 0 => none
    | k+1 => do
      let h ← chooseShift A L xs
      let v ← walk a b W (l+1) k (cut A h)
      return (h::v.1,v.2)

def Middle (η : ℝ) (d : ℕ) (S : Finset X) :=
  (2:ℝ)^(η*d) ≤ num S ∧ η*d/10 ≤ loss S

def AtEnd (W l d : ℕ) (η : ℝ) (S : Finset X) : Kind → Prop
  | .primal => p^(W*l) ≤ S.card ∧ num S ≤ 2^(η*d)
  | .spectral => p^(W*l) ≤ (rows S L).card ∧ num (rows S L) ≤ 2^(η*d)
  | .middle => Middle η d S

def Complete (W l d gas : ℕ) (η : ℝ) (path : List X) (flag : Kind) :=
  path.length ≤ gas ∧ AtEnd L W (l+path.length) d η (follow A path) flag

theorem continued {gas : ℕ} {h : X} {path : List X} {flag : Kind}
    (r : Complete (cut A h) L W (l+1) d gas η path flag) :
    Complete A L W l d (gas+1) η (h::path) flag := by
  rw [Complete,List.length_cons,follow,show l+(path.length+1) = l+1+path.length by omega]
  exact ⟨Nat.succ_le_succ r.1,r.2⟩

omit [Fintype X] [Fintype Y] in
theorem follow_change (e : X ≃+ Y) (u : carries e.toEquiv A B) (path : List X) :
    carries e.toEquiv (follow A path) (follow B (path.map e)) := by
  induction path generalizing A B with
  | nil => exact u
  | cons h _ ih => exact ih _ (cut_change A e u h)

end QIso.Thinning

