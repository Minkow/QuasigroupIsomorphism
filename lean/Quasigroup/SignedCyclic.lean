import Quasigroup.CyclicPair
import Quasigroup.SignedExpansion

/-! A single vector generates both signs additively, even in characteristic two. The proof uses only moves between distinct indices and opposite signs. -/
noncomputable section
set_option autoImplicit false
open scoped Classical TensorProduct
namespace QIso.Signed
open Parabolic Parabolic.Side Detection Tensor
universe u v w r l i j t m
variable {K : Type u} [Field K] {I : Type v} [DecidableEq I]
  {s : Shape K} {i j k a b c : I} {d e f : Side} {x y : K}
local notation "End" => AddMonoid.End

variable [Fintype I]

variable {G : Type w} [Group G] [DistribMulAction G (V I K)]

open Moving CyclicScan
variable {F : Component s I G} {form : Bool}

def seed (K : Type u) [Field K] (i : I) : V I K := atom pos i 1 + atom neg i 1

variable (h : HasRoots F form Set.univ) (T : AddSubgroup (V I K))
  (act : ∀ g : G, ∀ z ∈ T, g • z ∈ T)

include h act in
theorem HasRoots.obtain_atom {z : V I K} (hz : z ∈ T) (d : Side) (n : i ≠ j)
    (one : row d j z = 1) (off : row (opp d) i z = 0) (x : K) : atom d i x ∈ T := by
  obtain ⟨g,_,e⟩ := h d (opp d) (.inr rfl) i trivial j trivial n (weight s (opp d) x)
  have r := T.sub_mem (act g z hz) hz
  change acts (V I K) g z - z ∈ T at r
  rwa [e,push_atom,weight_invol,opp_opp,one,mul_one,off,mul_zero,map_zero,add_zero,
    add_sub_cancel_left] at r

include h in
theorem HasRoots.cyclic [Nontrivial I] (o : I) : Spans G (seed K o) := by
  intro U st m z
  have away (d : Side) (i : I) (n : i ≠ o) (x : K) : atom d i x ∈ U := by
    apply h.obtain_atom U st m d n _ _ x
    · rw [seed,map_add]
      cases d <;> rw [row_self] <;> simp [show row pos o (atom neg o (1:K)) = 0 by rfl,
        show row neg o (atom pos o (1:K)) = 0 by rfl]
    rw [seed,map_add,row_away _ _ n,row_away _ _ n,zero_add]
  refine by_atoms (· ∈ U) U.zero_mem (fun _ _ => U.add_mem) ?_ z
  intro d i x
  by_cases n : i = o
  · subst i
    obtain ⟨j,b⟩ := exists_ne o
    exact h.obtain_atom U st (away d j b 1) d b.symm (row_self ..) (row_opp ..) x
  exact away d i n x

end QIso.Signed
