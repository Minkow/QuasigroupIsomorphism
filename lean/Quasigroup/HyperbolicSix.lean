import Quasigroup.HyperbolicSpare
import Quasigroup.HyperbolicSwap

/-! Two signed interchanges through a common spare pair suffice. No restriction is imposed on the relative position of the two input pairs. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Hyperbolic
open Parabolic
universe u v w z
variable {K : Type u} [Field K] {I : Type v} [Fintype I]
    {s : Shape K} {x y a b u v w z : V I K}
variable {g h : Aut I K} {S : List (V I K)}

theorem via_pair (f : Across s u v a b) (t : Across s u v x y)
    (ha : Free s S a) (hb : Free s S b) (hx : Free s S x) (hy : Free s S y)
    (su : Free s S u) (sv : Free s S v) :
    ∃ g, Short (roots s S) 6 g ∧ g a = x ∧ g b = y :=
  ⟨t.swap*f.reverse.swap,(t.short su sv hx hy).mul (f.reverse.short ha hb su sv),
    (congrArg t.swap f.reverse.first).trans t.first,(congrArg t.swap f.reverse.second).trans t.second⟩

theorem through (p : Pair s a b) (q : Pair s x y)
    (ha : Free s S a) (hb : Free s S b) (hx : Free s S x) (hy : Free s S y)
    (big : 2*(S.length+4) < Fintype.card I) :
    ∃ g, Short (roots s S) 6 g ∧ g a = x ∧ g b = y := by
  obtain ⟨u,v,r,hu,hv⟩ := fresh s (a::b::x::y::S) (by simpa only [List.length_cons] using big)
  obtain ⟨ua,hu⟩ := hu.of_cons
  obtain ⟨ub,hu⟩ := hu.of_cons
  obtain ⟨ux,hu⟩ := hu.of_cons
  obtain ⟨uy,su⟩ := hu.of_cons
  obtain ⟨va,hv⟩ := hv.of_cons
  obtain ⟨vb,hv⟩ := hv.of_cons
  obtain ⟨vx,hv⟩ := hv.of_cons
  obtain ⟨vy,sv⟩ := hv.of_cons
  have f : Across s u v a b := ⟨r,p,ua,ub,va,vb⟩
  have t : Across s u v x y := ⟨r,q,ux,uy,vx,vy⟩
  exact via_pair f t ha hb hx hy su sv

theorem cover (p : Pair s a b) (ha : Free s S a) (hb : Free s S b)
    (big : 2*(S.length+4) < Fintype.card I) (m : g ∈ group s S) :
    ∃ r, Short (roots s S) 6 r ∧ r⁻¹*g ∈ fixed [a,b] := by
  obtain ⟨r,h,u,v⟩ := through p ((safe m).pair p) ha hb (still m ha) (still m hb) big
  exact ⟨r,h,residual_iff.mpr ⟨u.symm,v.symm⟩⟩

end QIso.Hyperbolic

