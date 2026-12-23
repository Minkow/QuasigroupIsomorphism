import Quasigroup.HyperbolicLevi
import Quasigroup.LinearSupport

/-! Represent the linear support vectors and the dual tests in the two halves of one hyperbolic space. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Hyperbolic
open Parabolic Matrix
universe u v w z
variable {K : Type u} [Field K] {I : Type v} [Fintype I]
    {s : Shape K} {x y a b u v w z : V I K}
variable {g h : Aut I K} {S : List (V I K)}
variable [DecidableEq I] {r t : I → K}

def Binds (s : Shape K) (Q : Subgroup (SpecialLinearGroup I K)) (S : List (V I K)) :=
  ∀ L : SpecialLinearGroup I K, levi s L ∈ fixed S → L ∈ Q

theorem reads (s : Shape K) (L : SpecialLinearGroup I K) (y : I → K)
    (m : levi s L (low (bar s y)) = low (bar s y)) (x : I → K) :
    dot y (L.val *ᵥ x) = dot y x := by
  have a := (safe (levi_mem s L)).form (high x) (low (bar s y))
  have k : levi s L (high x) = high (L.val *ᵥ x) := (levi_tracks s L).left x
  rw [k,m,low_right,low_right,twice] at a
  change y ⬝ᵥ (L.val *ᵥ x) = y ⬝ᵥ x
  rw [dotProduct_comm,dotProduct_comm y x]
  exact a

theorem bounded_tests [Finite K] (s : Shape K) (Q : Subgroup (SpecialLinearGroup I K))
    {b : ℝ} (nonneg : 0 ≤ b) (large : 200*(1+b) ≤ Fintype.card I)
    (idx : Real.logb (Nat.card K) Q.index ≤ b*Fintype.card I) :
    ∃ L : List (V I K), (L.length:ℝ) ≤ 336*b ∧ Binds s Q L := by
  obtain ⟨n,h,x,f,d⟩ := SmallIndex.short_support Q nonneg large idx
  choose y hy using fun j => dot_onto (f j)
  let A := List.ofFn (fun j => high (x j))
  let B := List.ofFn (fun j => low (bar s (y j)))
  refine ⟨A++B,?_,?_⟩
  · simp only [List.length_append,A,B,List.length_ofFn,Nat.cast_add]
    linarith
  intro M v
  apply d
  · intro j
    have t := fixed_iff.mp v (high (x j)) (List.mem_append_left _ (List.mem_ofFn.mpr ⟨j,rfl⟩))
    have r : levi s M (high (x j)) = high (M.val *ᵥ x j) := (levi_tracks s M).left _
    exact congrArg Prod.fst (r.symm.trans t)
  intro j z
  have t := fixed_iff.mp v (low (bar s (y j)))
    (List.mem_append_right _ (List.mem_ofFn.mpr ⟨j,rfl⟩))
  rw [←hy j]
  exact reads s M _ t _

end QIso.Hyperbolic

