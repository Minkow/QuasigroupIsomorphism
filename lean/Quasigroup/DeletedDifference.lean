import Quasigroup.DeletedTriple

/-! Take one difference in an invariant space at the marked point.
Three-cycles are used only on the complement of the marked letters. -/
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
theorem difference (a : i ∉ A) (b : j ∉ A) (c : k ∉ A)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) (m : Q x ∈ W) :
    ∃ y : Space p I, Q y ∈ W ∧ y.val j = x.val i - x.val j ∧
      ∀ z, z ≠ i → z ≠ j → z ≠ k → y.val z = 0 := by
  have ev : (round i j k).sign = 1 := by
    rw [round,Equiv.Perm.sign_mul,Equiv.Perm.sign_swap ij,Equiv.Perm.sign_swap jk]
    decide
  obtain ⟨g,u,s⟩ := rich _ ev
  obtain ⟨v,l,r⟩ := s (mark p A d)
  have e : v = mark p A d := by
    apply Subtype.ext
    funext z
    obtain ⟨z,rfl⟩ := (round i j k).surjective z
    rw [l,round_mark a b c]
  have h : g ∈ H ⊓ stabilizes (Q (mark p A d)) := ⟨u,r.symm.trans (congrArg Q e)⟩
  obtain ⟨w,t,f⟩ := s x
  refine ⟨w-x,?_,?_,?_⟩
  · rw [map_sub,f]
    exact W.sub_mem (inv ⟨g,h⟩ _ m) m
  · have p := t i
    rw [round_hit _ ij ik] at p
    exact congrArg (· - x.val j) p
  intro z a b c
  have q := t z
  rw [round_miss a b c] at q
  exact sub_eq_zero.mpr q

end QIso.CyclicScan.Deleted
