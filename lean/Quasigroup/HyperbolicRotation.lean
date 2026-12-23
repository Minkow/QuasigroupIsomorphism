import Quasigroup.HyperbolicSpread

/-! Conjugating a same-half root by a prime-field two-plane rotation. The order-three calculation uses the sign in the shape, including in characteristic two. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Hyperbolic
open Parabolic
universe u v w z
variable {K : Type u} [Field K] {I : Type v} [Fintype I]
    {s : Shape K} {x y a b u v w z : V I K}
variable {g h : Aut I K} {S : List (V I K)}
variable {P : Subgroup (Aut I K)} {d : Bool}

theorem Safe.comm_change (t : Safe s g) (f : Flat s x y)
    (h : ∀ z, move s (g x) (g y) z = move s x y z) : Commute g f.aut := by
  apply LinearEquiv.ext
  intro z
  change g (move s x y z) = move s x y (g z)
  rw [t.moves,h]

theorem Safe.comm_neg (t : Safe s g) (f : Flat s x y) (a : g x = -x) (b : g y = -y) :
    Commute g f.aut := by
  apply t.comm_change f
  intro z
  rw [a,b,move,move,← neg_one_smul K x,← neg_one_smul K y,scale,scale']
  simp

theorem Safe.comm_rotation (t : Safe s g) (f : Flat s x y) (sign : s.η = -1)
    (a : g x = y) (b : g y = -x-y) : Commute g f.aut := by
  apply t.comm_change f
  intro z
  have k (v : V I K) : s.form z v = s.σ (s.form v z) := by
    rw [flip s v z,sign,neg_neg,one_mul]
  rw [a,b,move,move,k (-x-y),k y]
  rw [sub_eq_add_neg,←neg_one_smul K x,←neg_one_smul K y,s.form_add,scale,scale]
  simp [add_smul]
  abel

theorem Safe.comm_dual (t : Safe s g) (f : Flat s x y) (sign : s.η = -1)
    (a : g x = -x+y) (b : g y = -x) : Commute g f.aut := by
  apply t.comm_change f
  intro z
  have k (v : V I K) : s.form z v = s.σ (s.form v z) := by
    rw [flip s v z,sign,neg_neg,one_mul]
  rw [a,b,move,move,k (-x),k y]
  rw [←neg_one_smul K x,s.form_add,scale]
  simp [add_smul]
  abel

end QIso.Hyperbolic

