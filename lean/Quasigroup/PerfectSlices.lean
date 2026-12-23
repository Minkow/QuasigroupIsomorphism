import Quasigroup.ResidueControl
import Mathlib.GroupTheory.Commutator.Finite

/-! Take the stable derived subgroup of each coordinate preimage.
Its join is exactly the global stable derived subgroup. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Separation
open Subgroup
universe u v w
variable {G : Type u} [Group G] {H K L T : Subgroup G}

variable {ι : Type w} {C : ι → Type v} [∀ i, Group (C i)] {π : G →* ∀ i, C i}
    {P : ι → Subgroup G}

variable {b : ℕ}

theorem perfect_pi [Finite ι] (h : ∀ i, Perfect (⊤ : Subgroup (C i))) :
    Perfect (⊤ : Subgroup (∀ i, C i)) := by
  unfold Perfect at *
  have eq := commutator_pi_pi_of_finite (fun i => (⊤ : Subgroup (C i))) (fun i => ⊤)
  simpa only [h,Subgroup.pi_top] using eq

def axis (π : G →* ∀ i, C i) (i : ι) : Subgroup G where
  carrier := {x | ∀ j, i ≠ j → π x j = 1}
  one_mem' j _ := by simp
  mul_mem' {x y} hx hy j h := by simp [hx j h,hy j h]
  inv_mem' {x} hx j h := by simp [hx j h]

instance axis_normal (i : ι) : (axis π i).Normal where
  conj_mem x hx g j h := by simp [show π x j = 1 from hx j h]

abbrev component (π : G →* ∀ i, C i) (b : ℕ) (i : ι) :=
  derived (axis π i) b

theorem axis_onto (sur : Function.Surjective π) (i : ι) :
    (axis π i).map ((Pi.evalMonoidHom C i).comp π) = ⊤ := by
  apply top_unique
  intro a _
  obtain ⟨x,e⟩ := sur (Pi.mulSingle i a)
  refine ⟨x,fun j h => ?_,?_⟩
  · rw [e,Pi.mulSingle_eq_of_ne h.symm]
  change π x i = a
  rw [e,Pi.mulSingle_eq_same]

theorem components (sur : Function.Surjective π) (h : ∀ i, Perfect (⊤ : Subgroup (C i)))
    (b : ℕ) : Slices π (component π b) where
  normal i := inferInstance
  off i g m := show g ∈ axis π i from by
    have le (k : ℕ) : derived (axis π i) k ≤ axis π i := by
      induction k with
      | zero => exact le_rfl
      | succ k ih => exact (commutator_le_self _).trans ih
    exact le b m
  covers i a := by
    have full : (component π b i).map ((Pi.evalMonoidHom C i).comp π) = ⊤ := by
      rw [component,projection,axis_onto sur,(h i).stays]
    exact show a ∈ (component π b i).map ((Pi.evalMonoidHom C i).comp π)
      from by rw [full]; exact mem_top _

theorem Slices.exact [Finite G] [IsSolvable π.ker] [Fintype ι] (s : Slices π P)
    (p : ∀ i, Perfect (P i)) (room : Nat.card G < 2^(b+1)) :
    Finset.univ.sup P = finalPart G b := by
  haveI := s.join_normal Finset.univ
  exact le_antisymm (Finset.sup_le fun i _ => (p i).contained le_top b)
    (residue_le π s.full room)

theorem product_equals [Finite G] [IsSolvable π.ker] [Fintype ι] (sur : Function.Surjective π)
    (h : ∀ i, Perfect (⊤ : Subgroup (C i))) (room : Nat.card G < 2^(b+1)) :
    Finset.univ.sup (component π b) = finalPart G b :=
  (components sur h b).exact
    (fun i => stable (axis π i) ((Nat.card_le_card_of_injective _ Subtype.val_injective).trans_lt room)) room

end QIso.Separation
