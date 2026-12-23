import Quasigroup.HyperbolicMask

/-! Match one more prescribed pair while fixing the axes already matched. A reserve of nine pairs suffices at each step. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Hyperbolic
open Parabolic
universe u v w z
variable {K : Type u} [Field K] {I : Type v} [Fintype I]
    {s : Shape K} {x y a b u v w z : V I K}
variable {g h : Aut I K} {S : List (V I K)}
variable [DecidableEq I] {A B : Set I}

theorem align (p : Pair s a b) (q : Pair s x y)
    (ha : Free s (slots K A) a) (hb : Free s (slots K A) b)
    (hx : Free s (slots K A) x) (hy : Free s (slots K A) y)
    (big : 8 < Fintype.card (↥(Aᶜ : Set I))) :
    ∃ g ∈ elementaryGroup s I, Holds A g ∧ g a = x ∧ g b = y := by
  obtain ⟨u,v,r,m,n,z,w⟩ := outside_pair s A [a,b,x,y] (by simpa using big)
  have f : Across s u v a b := ⟨r,p,m _ (by simp),m _ (by simp),n _ (by simp),n _ (by simp)⟩
  have t : Across s u v x y := ⟨r,q,m _ (by simp),m _ (by simp),n _ (by simp),n _ (by simp)⟩
  obtain ⟨g,h,i,j⟩ := via_pair f t ha hb hx hy z w
  have k : group s (slots K A) ≤ elementaryGroup s I := shrink (fun _ _ => by simp [Free])
  exact ⟨g,k h.inside,mask.mpr (fixes _ _ h.inside),i,j⟩

theorem next (e : Safe s g) (t : Holds A g) {i : I} (n : i ∉ A)
    (big : 8 < Fintype.card (↥(Aᶜ : Set I))) :
    ∃ h ∈ elementaryGroup s I, Holds (insert i A) (h*g) := by
  obtain ⟨a,b⟩ := outside K n
  have c := vacant s a
  have d := vacant s b
  obtain ⟨h,m,f,j,k⟩ := align (e.pair (standard _ i)) (standard _ i)
    (preserves e t c) (preserves e t d) c d big
  refine ⟨h,m,?_⟩
  intro z l
  rcases Set.mem_insert_iff.mp l with rfl|u
  · exact ⟨j,k⟩
  exact ⟨(congrArg h (t z u).1).trans (f z u).1,(congrArg h (t z u).2).trans (f z u).2⟩

end QIso.Hyperbolic

