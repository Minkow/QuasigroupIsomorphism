import Quasigroup.JointEnlarged
import Quasigroup.DeletedLowRank

/-! An alternating normal subgroup in deleted coordinates is
detected by the ambient vector test itself. The overgroup need not be
recognized, nor is its automorphism group classified. -/
noncomputable section
set_option autoImplicit false
open scoped Classical TensorProduct
namespace QIso.Tensor.Problem
open Gluing Gluing.Patch Short Module
attribute [local instance] diagonal
universe u v w t i
variable {p : ℕ} [Fact p.Prime] {m n L h a b : ℕ} (Q : Problem.{u,v,w} p)

open CyclicScan
variable {Q} {H : Subgroup Q.G} {U V : Submodule (ZMod p) Q.X}

open Schreier
variable {x y z : Q.X}


open Deleted
variable {I : Type i} [Fintype I] {F : Space p I →ₗ[ZMod p] Q.X}

theorem ambient_deleted (m : Model H F) (rich : Rich H F) (n : H.Normal)
    (room : 12*p ≤ Fintype.card I) : ¬ NoSplit (⊤ : Subgroup Q.G) := by
  have big : 24 ≤ Fintype.card I := by have := (Fact.out : p.Prime).two_le; omega
  letI : Nonempty I := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨k,hk,a,b⟩ := margin p _ (Fact.out : p.Prime).two_le room
  obtain ⟨T,_,ht⟩ := Finset.exists_subset_card_eq
    (s := (Finset.univ : Finset I)) (n := k) (by rw [Finset.card_univ]; omega)
  subst k
  have short : 2*T.card < Fintype.card I := by omega
  have pos : T.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨i,out,_⟩ := sparse T short (Equiv.refl _)
  let x := F (mark p T hk)
  let U := LinearMap.range (F.comp (incl p T))
  let V := (plateau p T).map F
  let Z := insideAll (⊤ ⊓ stabilizes x) V
  have ud : dim U + 1 = T.card := rank_image m pos ⟨i,out⟩
  have sub : U ≤ Z := inside_lower (invariant_part m T hk short) n (by
    intro W s d
    exact low_rank hk rich s m b (show dim W < T.card by omega))
  have lo : dim U ≤ dim Z := Submodule.finrank_mono sub
  have hi : dim Z ≤ T.card+1 :=
    (Submodule.finrank_mono (inside_le (H := ⊤ ⊓ stabilizes x) (U := V))).trans
      (plateau_rank out F)
  have amb : Fintype.card I ≤ Q.a + 2 ∧ Q.a + 1 ≤ Fintype.card I := ambient m
  have eq : finrank (ZMod p) (Q.X ⧸ Z) + dim Z = Q.a := Z.finrank_quotient_add_finrank
  intro h
  apply h
  refine ⟨x,Z,inside_stable,?_,?_⟩
  · change 4 * dim Z ≤ 3 * Q.a
    omega
  change 4 * finrank (ZMod p) (Q.X ⧸ Z) ≤ 3 * Q.a
  omega

theorem Base.excludes_deleted [Nonempty I] {k : ℕ} (b : Q.Base k) (high : 20*Q.a ≤ k)
    {C : Q.Candidate} (n : C.H.Normal) (m : Model C.H F) (rich : Rich C.H F) : False := by
  have big := lt_of_le_of_lt (Nat.pow_le_pow_right (Fact.out : p.Prime).pos high) b.big
  exact ambient_deleted m rich n (enough (Fact.out : p.Prime).two_le b.pos le_rfl
    (ambient m).1 big (deleted_order m)) b.rigid

end QIso.Tensor.Problem
