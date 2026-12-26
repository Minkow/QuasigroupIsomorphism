import Supplement.Recognition.Singular
import Supplement.PolarPair.Slide

/-!
# Totally singular subspaces from spare planes

Adjoin the first endpoint of a spare hyperbolic pair. The second
endpoint separates it from the old subspace.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.FullDegree
open Module Submodule Recognition Isometry PolarPair
open Polar hiding step
universe v w u
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
  {O : Model K V}

theorem enlarge {U : Submodule K V} (h : Totally O U)
    (P : Pair O) (a : P.u ∈ perp O.B U) : Totally O (U ⊔ K ∙ P.u) := by
  have r : Singular O P.u := ⟨P.uu,P.qu⟩
  constructor
  · intro x hx y hy
    obtain ⟨v,m,t,b,rfl⟩ := Submodule.mem_sup.mp hx
    obtain ⟨w,n,s,c,rfl⟩ := Submodule.mem_sup.mp hy
    obtain ⟨i,rfl⟩ := mem_span_singleton.mp b
    obtain ⟨j,rfl⟩ := mem_span_singleton.mp c
    rw [O.B.add_left,O.B.add,O.B.scale_left,O.B.add,O.B.scale,O.B.scale,
      h.1 v m w n,a w n,O.B.flip_zero (a v m),P.uu]
    ring
  intro x hx
  obtain ⟨v,m,t,b,rfl⟩ := Submodule.mem_sup.mp hx
  obtain ⟨i,rfl⟩ := mem_span_singleton.mp b
  exact ((h.singular m).add (r.scale i)
    (by rw [O.B.scale,O.B.flip_zero (a v m),mul_zero])).2

theorem room [Finite K] [Finite V] (O : Model K V) (r : ℕ)
    (d : 2*r+1 ≤ finrank K V) : Room O r := by
  induction r with
  | zero =>
    refine ⟨⊥,Nat.zero_le _,?_,?_⟩
    · intro x hx y _
      rw [mem_bot] at hx
      rw [hx,O.B.zero_left]
    intro x hx
    rw [mem_bot] at hx
    rw [hx,q_origin]
  | succ r ih =>
    obtain ⟨U,l,a,b⟩ := ih (by omega)
    by_cases h : r+1 ≤ finrank K U
    · exact ⟨U,h,a,b⟩
    obtain ⟨P,m,n⟩ := spare O U (by omega)
    have s : U < U ⊔ K ∙ P.u := lt_of_le_not_ge le_sup_left (fun e =>
      one_ne_zero (P.vu.symm.trans (n _ (e (Submodule.mem_sup_right (mem_span_singleton_self _))))))
    letI : FiniteDimensional K V := Module.Finite.of_finite
    exact ⟨_,Nat.succ_le_of_lt (lt_of_le_of_lt l (Submodule.finrank_lt_finrank_of_lt s)),
      enlarge ⟨a,b⟩ P m⟩

end QIso.Supplement.FullDegree
