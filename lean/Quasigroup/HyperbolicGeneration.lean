import Quasigroup.HyperbolicAttach

/-! Generation on the retained subspace needs only pairs of pure directions. No generation theorem for an ambient classical group is used here. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Hyperbolic
open Parabolic
universe u v w z
variable {K : Type u} [Field K] {I : Type v} [Fintype I]
    {s : Shape K} {x y a b u v w z : V I K}
variable {g h : Aut I K} {S : List (V I K)}

variable {P : Subgroup (Aut I K)}

theorem Known.generates (h : Known s S P) (e : Split s S)
    (big : 2*(S.length+2) < Fintype.card I) : group s S ≤ P := by
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨u,v,a,b,t,rfl⟩
  obtain ⟨x,y,p,r,q⟩ := spare s (u::v::S) (by simpa only [List.length_cons] using big)
  obtain ⟨xu,r⟩ := r.of_cons
  obtain ⟨xv,sx⟩ := r.of_cons
  obtain ⟨yu,q⟩ := q.of_cons
  obtain ⟨yv,sy⟩ := q.of_cons
  have f : Flat s (high x) u := ⟨p.fst,t.fst,xu⟩
  have g : Flat s (low y) v := ⟨p.snd,t.snd,yv⟩
  exact f.join g t p (symm yu) xv
    (h.attach e (by omega) sx a (Or.inl rfl) f) (h.attach e (by omega) sy b (Or.inr rfl) g)

theorem retained (L : List (V I K)) (big : 2*(4*L.length+28) < Fintype.card I)
    (h : Known s L P) :
    ∃ T, Stage s T ∧ T.length ≤ 4*L.length ∧
      group s T ≤ P ∧ group s [] ⊓ fixed T ≤ P := by
  obtain ⟨T,e,n,f⟩ := complete s L big
  have k : Known s T P := fun {a b} x y u v t => h (f a x) (f b y) u v t
  have m := k.generates e.split (by omega)
  exact ⟨T,e,n,m,e.trim.trans m⟩

end QIso.Hyperbolic

