import Quasigroup.HyperbolicCross
import Quasigroup.HyperbolicAxes

/-! One pair in the auxiliary block supplies both endpoints of every bracket on its complement. The pair is chosen only after the two linear tests. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Hyperbolic
open Parabolic
universe u v w z
variable {K : Type u} [Field K] {I : Type v} [Fintype I]
    {s : Shape K} {x y a b u v w z : V I K}
variable {g h : Aut I K} {S : List (V I K)}

variable {P : Subgroup (Aut I K)} {T : List (V I K)}
    {J : Type w} [Fintype J] [DecidableEq I] (e : J ↪ I)

def constraints (s : Shape K) (S T : List (V I K)) :=
  combine s (Set.range e) S T ++ axes K e

omit [Fintype I] in
theorem constraints_length : (constraints e s S T).length =
    S.length + T.length + 2*Fintype.card J := by
  rw [constraints,List.length_append,axes_length,combine,List.length_append,List.length_map]

theorem two (d : Mixed s P 1 S) (f : Mixed s P (twist s (Set.range e)) T)
    (sz : 2*(S.length + T.length) < Fintype.card J) :
    Known s (constraints e s S T) P := by
  obtain ⟨a,b,p,u,v,w⟩ := window s (combine s (Set.range e) S T) e (by
    rwa [combine,List.length_append,List.length_map])
  have i : Zeros (Set.range e)ᶜ (high a) := fun j h => ⟨(w j h).1,rfl⟩
  have j : Zeros (Set.range e)ᶜ (low b) := fun j h => ⟨rfl,(w j h).2⟩
  intro x y sx sy px py t
  have zx := away_axes e sx.append.2
  have zy := away_axes e sy.append.2
  have l : Flat s (high a) x := ⟨p.fst,t.fst,symm (apart s zx i)⟩
  have r : Flat s (low b) y := ⟨p.snd,t.snd,symm (apart s zy j)⟩
  exact l.join r t p (apart s zx j) (symm (apart s zy i))
    (cross d f u sx.append.1 i zx (Or.inl rfl) px l)
    (cross d f v sy.append.1 j zy (Or.inr rfl) py r)

end QIso.Hyperbolic

