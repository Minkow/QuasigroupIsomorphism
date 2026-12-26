import Supplement.LinearPair.Roots

/-!
# Perfection of SL by elementary commutators

In dimension at least three use two adjacent roots. Over a field
of order at least four the split torus already suffices, including
in dimension two.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.SL
open _root_.Matrix (SpecialLinearGroup)
open Subgroup BlockTest
open BlockTest.Standard
attribute [local instance] naturalAction
universe v
variable {K T : Type v} [Field K] [Group T] {N : Type} [Fintype N] [DecidableEq N]
  {i j k l : N} {π : SpecialLinearGroup N K →* T}

theorem derived [Finite K] (h : 2 < Fintype.card N ∨ 3 < Nat.card K) :
    ⁅(⊤ : Subgroup (SpecialLinearGroup N K)),⊤⁆ = (⊤ : Subgroup (SpecialLinearGroup N K)) := by
  apply generated
  intro i j ij x
  rcases h with high|large
  · obtain ⟨k,_,z⟩ := Finset.exists_mem_notMem_of_card_lt_card (show
      ({i,j} : Finset N).card < (Finset.univ : Finset N).card by
        rwa [Finset.card_pair ij,Finset.card_univ])
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at z
    rw [←mul_one x,←across ij (Ne.symm z.1) z.2]
    exact commutator_mem_commutator (mem_top _) (mem_top _)
  obtain ⟨a,r⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := Kˣ)
  have nz : (a : K)^2 ≠ 1 := by
    intro t
    have l : a^2 = 1 := Units.ext (by rw [Units.val_pow_eq_pow_val,t,Units.val_one])
    have u := orderOf_le_of_pow_eq_one (by decide : 0 < 2) l
    rw [r,Nat.card_units] at u
    omega
  obtain ⟨g,_,t⟩ := contains_pair (H := ⊤) (fun _ _ _ _ => trivial) ij a.ne_zero
  let b := x / ((a : K)^2 - 1)
  have u := diagonal_action t ij b ((a : K)^2) (by
    simp only [balance,ite_true,if_neg ij.symm]
    rw [sq,mul_inv_cancel_right₀ a.ne_zero])
  have s : (a : K)^2 * b = x + b := by
    have z : ((a : K)^2-1)*b = x := mul_div_cancel₀ _ (sub_ne_zero.mpr nz)
    rw [sub_mul,one_mul] at z
    exact sub_eq_iff_eq_add.mp z
  have y : ⁅g,move K ij b⁆ = move K ij x := by
    rw [commutatorElement_def,u,mul_inv_cancel_right,s,←Steinberg.add_move,mul_inv_cancel_right]
  rw [←y]
  exact commutator_mem_commutator (mem_top _) (mem_top _)

end QIso.Supplement.SL
