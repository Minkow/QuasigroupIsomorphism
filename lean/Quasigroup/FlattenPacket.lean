import Quasigroup.FlattenList

/-! At a fixed arity a branch is determined by its key and the ordered pairs of a graph and its child. Packaging the pair avoids identifying child spaces by hand. -/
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
open Shared (datum Data projector)

def arity : {t : Shape.{u}} → Formula Z t → ℕ
  | _, .constant _ => 0
  | _, @Formula.branch _ _ _ n _ _ _ => n

def packet : Formula Z (C::t) →
    Σ n : ℕ, Key (C::t) Z × (Fin n → Data Z (C::t))
  | @Formula.branch _ _ _ n K g A => ⟨n,K,fun i => ⟨g i,A i⟩⟩

theorem at_branch (e : Move (B::s) (C::t)) (K : Key (B::s) Z)
    (g : Fin n → Chart (B::s)) (A : (i : Fin n) → Formula Z (g i).domain)
    (L : Key (C::t) Z)
    (h : Fin n → Chart (C::t)) (D : (i : Fin n) → Formula Z (h i).domain) :
    (Formula.branch K g A).push e = Formula.branch L h D ↔
      K.push e = L ∧ ∀ i, datum (g i) (A i) e = ⟨h i,D i⟩ := by
  cases e with
  | cons a e =>
    constructor
    · intro v
      have m := congrArg packet v
      have o :
          (K.push (.cons a e),fun i => datum (g i) (A i) (.cons a e)) =
          (L,fun i => (⟨h i,D i⟩ : Data Z (C::t))) := eq_of_heq (Sigma.mk.inj m).2
      exact ⟨(Prod.mk.inj o).1,congrFun (Prod.mk.inj o).2⟩
    rintro ⟨k,w⟩
    exact congrArg₂ Shared.unpack k (funext w)

theorem different (e : Move (B::s) (C::t)) (K : Key (B::s) Z)
    (g : Fin n → Chart (B::s)) (A : (i : Fin n) → Formula Z (g i).domain)
    (L : Key (C::t) Z)
    (h : Fin m → Chart (C::t)) (D : (i : Fin m) → Formula Z (h i).domain)
    (a : n ≠ m) : (Formula.branch K g A).push e ≠ Formula.branch L h D := by
  cases e
  exact fun u => a (congrArg arity u)

end QIso.Flatten

