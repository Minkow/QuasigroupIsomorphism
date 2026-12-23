import Quasigroup.DeletedDifference
import Quasigroup.DeletedPivot

/-! A nonconstant restriction to the unmarked letters supplies one
independent pivot per unmarked letter except for four auxiliary letters. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.CyclicScan.Deleted
open Module Gluing Short Finset
universe u v w r
variable {G : Type u} [Group G] {V : Type v} [AddCommGroup V] [DistribMulAction G V]
  {p : ℕ} [Fact p.Prime] [Module (ZMod p) V] {I : Type w} [Fintype I]
  {H : Subgroup G} {Q : Space p I →ₗ[ZMod p] V} {W : Submodule (ZMod p) V}
  {A : Finset I} {i j k l : I} {x : Space p I}


variable (d : p ∣ A.card) (rich : Rich H Q)
  (inv : InvariantUnder ↥(H ⊓ stabilizes (Q (mark p A d))) W.toAddSubgroup)

include rich inv in
theorem contrast (m : Model H Q) (a : i ∉ A) (b : j ∉ A) (c : k ∉ A) (e : l ∉ A)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) (il : i ≠ l) (jl : j ≠ l)
    (u : Q x ∈ W) (v : x.val i ≠ x.val j)
    (S : Finset I) (ss : ∀ r ∈ S, r ∉ A ∧ r ≠ i ∧ r ≠ j ∧ r ≠ k ∧ r ≠ l) :
    S.card ≤ finrank (ZMod p) W := by
  obtain ⟨y,hy,hj,miss⟩ := difference d rich inv a b c ij ik jk u
  have make (r : S) : ∃ z : Space p I, Q z ∈ W ∧ z.val i = 0 ∧ z.val r.val ≠ 0 ∧
      ∀ t : S, r ≠ t → z.val t.val = 0 := by
    obtain ⟨ra,ri,rj,rk,rl⟩ := ss r r.property
    obtain ⟨z,hz,hit,away⟩ := difference d rich inv b ra e rj.symm jl rl hy
    refine ⟨z,hz,away _ ij ri.symm il,?_,?_⟩
    · rw [hit,hj,miss _ ri rj rk,sub_zero]
      exact sub_ne_zero.mpr v
    intro t h
    obtain ⟨_,_,tj,_,tl⟩ := ss t t.property
    exact away _ tj (fun eq => h (Subtype.ext eq.symm)) tl
  choose z f using make
  exact pivots m S i z (fun r => (f r).1) (fun r => (f r).2.1)
    (fun r => (f r).2.2.1) (fun r => (f r).2.2.2)

end QIso.CyclicScan.Deleted
