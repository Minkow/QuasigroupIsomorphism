import Quasigroup.HyperbolicClassical

/-! Treat the two directions of a hyperbolic pair alike. In the reverse direction the partner is rescaled to retain pairing one. -/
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

def Faces (d : Bool) (x : V I K) := if d then x = high x.1 else x = low x.2

theorem Faces.flat (m : Faces d x) (n : Faces d y) (s : Shape K) : Flat s x y := by
  cases d
  · change x = low x.2 at m
    change y = low y.2 at n
    rw [m,n]
    exact ⟨null_low _ _, null_low _ _, low_low _ _ _⟩
  change x = high x.1 at m
  change y = high y.1 at n
  rw [m,n]
  exact ⟨null_high _ _, null_high _ _, high_high _ _ _⟩

omit [Fintype I] in
theorem Faces.opp (m : Faces (!d) x) (n : Faces d y) : Opp x y := by
  cases d
  · exact Or.inl ⟨m,n⟩
  exact Or.inr ⟨m,n⟩

omit [Fintype I] in
theorem Faces.scale (m : Faces d x) (c : K) : Faces d (c • x) := by
  cases d
  · change x = low x.2 at m
    rw [m,←low_smul]
    rfl
  change x = high x.1 at m
  rw [m,←high_smul]
  rfl

theorem Pair.reorient (p : Pair s a b) : Pair s b ((-s.η) • a) := by
  refine ⟨p.snd,p.fst.smul _,?_⟩
  rw [scale',map_neg,p.back,neg_mul_neg,mul_comm,s.norm]

theorem facing (s : Shape K) (d : Bool) (S : List (V I K))
    (big : 2*S.length < Fintype.card I) :
    ∃ a b, Faces d a ∧ Faces (!d) b ∧ Pair s a b ∧ Free s S a ∧ Free s S b := by
  obtain ⟨x,y,p,h,k⟩ := spare s S big
  cases d
  · exact ⟨low y,(-s.η) • high x,rfl,(show Faces true (high x) from rfl).scale _,p.reorient,k,h.smul _⟩
  exact ⟨high x,low y,rfl,rfl,p,h,k⟩

end QIso.Hyperbolic

