import Quasigroup.HyperbolicProject

/-! Any pure vector that imposes a new constraint can be covered by removing one pure hyperbolic pair. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Hyperbolic
open Parabolic
universe u v w z
variable {K : Type u} [Field K] {I : Type v} [Fintype I]
    {s : Shape K} {x y a b u v w z : V I K}
variable {g h : Aut I K} {S : List (V I K)}

def Pure (x : V I K) := x = high x.1 ∨ x = low x.2

theorem restrict_high (e : Split s S) (m : Free s S z) {x : I → K}
    (r : ∀ z, Free s S z → s.form z y = s.form z (high x)) :
    s.form z (high y.1) = s.form z (high x) := by
  rw [on_high,on_high s x]
  have h := r (low z.2) (e z m).2
  rw [flip s (high y.1),low_right]
  rw [flip s y,low_right] at h
  exact h

theorem restrict_low (e : Split s S) (m : Free s S z) {x : I → K}
    (r : ∀ z, Free s S z → s.form z y = s.form z (low x)) :
    s.form z (low y.2) = s.form z (low x) := by
  rw [on_low,on_low s x,low_right]
  have h := r (high z.1) (e z m).1
  rw [high_left] at h
  exact h

theorem extra (e : Split s S) (j : Projects s S) (pure : Pure x)
    (m : Free s S z) (nz : s.form z x ≠ 0) :
    ∃ a b : I → K, Free s S (high a) ∧ Free s S (low b) ∧
      s.form (high a) (low b) ≠ 0 ∧
      ∀ w, Free s (high a::low b::S) w → s.form w x = 0 := by
  obtain ⟨y,k,r⟩ := j x
  rcases pure with t|t
  · have f (w) (p : Free s S w) : s.form w (high y.1) = s.form w x := by
      rw [t]
      exact restrict_high e p (fun u v => (r u v).trans (congrArg (s.form u) t))
    refine ⟨y.1,z.2,(e _ k).1,(e _ m).2,?_,?_⟩
    · intro h
      apply nz
      rw [←f _ m,on_high,symm h]
    intro w p
    rw [← f _ p.of_cons.2.of_cons.2,p.of_cons.1]
  have f (w) (p : Free s S w) : s.form w (low y.2) = s.form w x := by
    rw [t]
    exact restrict_low e p (fun u v => (r u v).trans (congrArg (s.form u) t))
  refine ⟨z.1,y.2,(e _ m).1,(e _ k).2,?_,?_⟩
  · intro h
    apply nz
    rw [←f _ m,on_low,h]
  intro w p
  rw [← f _ p.of_cons.2.of_cons.2,p.of_cons.2.of_cons.1]

end QIso.Hyperbolic

