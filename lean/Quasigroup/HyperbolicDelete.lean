import Quasigroup.HyperbolicSupport
import Quasigroup.HyperbolicReturn

/-! Stabilizing an ordered pair deletes it from the generating directions. The spare pair can depend on the short word. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Hyperbolic
open Parabolic
universe u v w z
variable {K : Type u} [Field K] {I : Type v} [Fintype I]
    {s : Shape K} {x y a b u v w z : V I K}
variable {g h : Aut I K} {S : List (V I K)}

theorem erase_word (p : Pair s a b) (ha : Free s S a) (hb : Free s S b)
    (big : 2*(S.length+28) < Fintype.card I)
    (w : Short (roots s S) 13 g) (e : g ∈ fixed [a,b]) :
    g ∈ group s (a::b::S) := by
  obtain ⟨T,n,t⟩ := w.supported
  obtain ⟨x,y,q,sx,sy⟩ := fresh s (a::b::(S++T)) (by
    simp only [List.length_cons,List.length_append]
    omega)
  obtain ⟨xa,sx⟩ := sx.of_cons
  obtain ⟨xb,sx⟩ := sx.of_cons
  obtain ⟨ya,sy⟩ := sy.of_cons
  obtain ⟨yb,sy⟩ := sy.of_cons
  have f : Across s a b x y := ⟨p,q,symm xa,symm ya,symm xb,symm yb⟩
  have m := t x y sx.append.2 sy.append.2
  have fix := fixed_iff.mp (fixes _ _ m)
  have c := f.comm (safe m) (two_iff.mp e).1 (two_iff.mp e).2
    (fix x (by simp)) (fix y (by simp))
  exact back (f.short ha hb sx.append.1 sy.append.1).inside f.first f.second c m

theorem delete_pair (p : Pair s a b) (ha : Free s S a) (hb : Free s S b)
    (big : 2*(S.length+28) < Fintype.card I) :
    group s S ⊓ fixed [a,b] = group s (a::b::S) := by
  apply le_antisymm
  · exact short_stabilizer (root_inv s S)
      (fun _ h => cover p ha hb (by omega) h) (fun _ w t => erase_word p ha hb big w t)
  refine le_inf (shrink (fun _ h => h.of_cons.2.of_cons.2)) ?_
  intro g m
  have f := fixed_iff.mp (fixes _ _ m)
  exact two_iff.mpr ⟨f a (by simp),f b (by simp)⟩

end QIso.Hyperbolic

