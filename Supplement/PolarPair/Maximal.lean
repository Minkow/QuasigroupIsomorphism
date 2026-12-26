import Supplement.PolarPair.Axes
import Supplement.PolarIndex.Plane

/-!
# Exhausting the hyperbolic pairs

Keep the residual form anisotropic. If only four pairs are
available in dimension at least nine, the remaining one or two
coordinates are nonzero and can be read from translations.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.PolarPair
open Module Submodule Subgroup Recognition Isometry
open Polar hiding step
universe v
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
  {O : Model K V} {x y z w : V} {t d : K}
  {g h : V ≃ₗ[K] V} {H : Subgroup (V ≃ₗ[K] V)}
open Trim
variable {n : ℕ} {C : Chart O n} {i j : Fin n}
variable {m : 4 ≤ n}

def Anisotropic (C : Chart O n) :=
  ∀ a : C.W, C.L a a = 0 → (O.marked = true → C.u a = 0) → a = 0

theorem maximal_chart [Finite V] [Finite K] (O : Model K V) :
    ∃ n, ∃ C : Chart O n, finrank K C.W ≤ 2 ∧ Anisotropic C := by
  generalize e : finrank K V = d
  induction d using Nat.strong_induction_on generalizing V with
  | h d ih =>
    by_cases t : ∃ x : V, x ≠ 0 ∧ O.N x = 0
    · obtain ⟨x,hx,h⟩ := t
      obtain ⟨b,q⟩ := O.vanishes h
      obtain ⟨y,l⟩ := O.unit hx
      obtain ⟨a,f,g,r⟩ := O.adjust b q l
      let P : Pair O := ⟨x,_,b,g,f,q,r⟩
      have s := P.rank
      obtain ⟨n,C,c,u⟩ := ih (finrank K P.part.rest) (by omega) P.residual rfl
      exact ⟨n+1,Polar.step P C,c,u⟩
    refine ⟨0,blank O,?_,?_⟩
    · change finrank K V ≤ 2
      by_contra! h
      exact t (PolarIndex.null O h)
    intro x k m
    apply by_contradiction
    intro l
    apply t
    refine ⟨x,l,?_⟩
    unfold Model.N
    split
    · exact m ‹_›
    exact k

theorem Anisotropic.off_tail (a : Anisotropic C) (b : C.W)
    (p : Singular O (tail C b)) : b = 0 := by
  apply a b
  · have k := p.1
    rw [value C,tail_entry,Trim.right_zero,zero_add] at k
    exact k
  intro q
  have k := p.2
  rw [mark C q,tail_entry] at k
  simpa [Parabolic.singular] using k

theorem Anisotropic.empty (a : Anisotropic C) (h : ∀ x, Singular O x) :
    finrank K C.W = 0 := by
  haveI : Subsingleton C.W := ⟨fun x y =>
    (a.off_tail x (h _)).trans (a.off_tail y (h _)).symm⟩
  exact finrank_zero_of_subsingleton

end QIso.Supplement.PolarPair
