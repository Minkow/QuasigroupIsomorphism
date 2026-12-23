import Quasigroup.FlattenRaise

/-! Rigid data use one failure instruction on mismatch and no equation otherwise. Each variable register contributes just one scalar test. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Flatten
open Plot Finset Fourier.Predictor
universe u v w a b c i j
variable {s t s' t' : Shape.{u}} {B C : Block.{u}} {Z : Type v}
  {X : Type a} {Y : Type b} {U : Type c} {V : Type w}
  [AddCommGroup X] [AddCommGroup Y] [AddCommGroup U] [AddCommGroup V]
  {m n k r : ℕ}

open Condition

def guard (P : Prop) : List (Condition X Y) := if P then [] else [fail]

theorem meet_guard (e : X ≃+ Y) (P : Prop) : Meets e (guard P) ↔ P := by
  by_cases h : P <;> simp [guard,h,Meets,Holds]

theorem guard_length (P : Prop) : (guard (X := X) (Y := Y) P).length ≤ 1 := by
  unfold guard
  split <;> simp

def same (x : X ≃+ Y) (q : X → ZMod n) (r : Y → ZMod n) :=
  ∀ y, q y = r (x y)

theorem match_at (x : X ≃+ Y) (q : X → ZMod n) (r : Y → ZMod n) :
    same x q r ↔ q ∘ x.symm = r := by
  constructor
  · intro h
    funext y
    exact (h _).trans (congrArg r (x.apply_symm_apply y))
  intro v y
  rw [← v,Function.comp_apply,AddEquiv.symm_apply_apply]

def keyList (A : Key s Z) (D : Key t Z) : List (Condition (Cell s) (Cell t)) := by
  obtain ⟨m,p,k,q,a,L⟩ := A
  obtain ⟨n,_,r,u,b,M⟩ := D
  by_cases h : m = n
  · subst n
    by_cases j : k = r
    · subst r
      exact guard (L = M) ++ List.ofFn (fun i : Fin k =>
        quad p ⟨q i,a i⟩ ⟨u i,b i⟩)
    exact [fail]
  exact [fail]

theorem key_size (A : Key s Z) (D : Key t Z) : (keyList A D).length ≤ 1 + A.k := by
  obtain ⟨m,p,k,q,a,L⟩ := A
  obtain ⟨n,c,r,u,b,M⟩ := D
  by_cases h : m = n
  · subst n
    by_cases j : k = r
    · subst r
      simp [keyList]
      exact guard_length (X := Cell s) (Y := Cell t) (L = M)
    simp [keyList,j]
  simp [keyList,h]

end QIso.Flatten

