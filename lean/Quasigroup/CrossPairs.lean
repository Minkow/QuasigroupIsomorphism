import Quasigroup.CrossBinary
import Quasigroup.CrossPower

/-! One central element and independent commutator pairs yield
all binary patterns by multiplying selected second generators. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Cross
open Subgroup Separation
universe u v w
variable {G : Type u} [Group G] {A B H R : Subgroup G}

local notation "End" => AddMonoid.End
variable {M : Type v} [AddCommGroup M] {x y : G} {U : AddSubgroup M}

variable {p l a b : ℕ}

variable {I : Type w} {t : G}

structure Pairs (t : G) (I : Type w) where
  left : I → G
  right : I → G
  lt : ∀ i, Commute (left i) t
  rt : ∀ i, Commute (right i) t
  pair : ∀ i, ⁅left i,right i⁆ = t
  apart : ∀ i j, i ≠ j → Commute (left i) (right j)

namespace Pairs
variable (P : Pairs t I)

theorem selected (S : Finset I) :
    ∃ y : G, ∀ i, P.left i*y*(P.left i)⁻¹ = if i ∈ S then t*y else y := by
  induction S using Finset.induction_on with
  | empty => exact ⟨1,by simp⟩
  | @insert j S out ih =>
    obtain ⟨y,e⟩ := ih
    refine ⟨P.right j*y,fun i => ?_⟩
    have split : P.left i*(P.right j*y)*(P.left i)⁻¹ =
        (P.left i*P.right j*(P.left i)⁻¹)*(P.left i*y*(P.left i)⁻¹) := by
      simp only [mul_assoc,inv_mul_cancel_left]
    rw [split,e]
    by_cases f : i = j
    · subst i
      have h := P.pair j
      rw [commutatorElement_def,mul_inv_eq_iff_eq_mul] at h
      rw [if_pos (Finset.mem_insert_self ..),if_neg out,h,mul_assoc]
    rw [(P.apart _ _ f).eq,mul_inv_cancel_right]
    by_cases m : i ∈ S
    · rw [if_pos m,if_pos (Finset.mem_insert_of_mem m),←mul_assoc,(P.rt j).eq,mul_assoc]
    rw [if_neg m,if_neg (by simp [f,m])]

theorem code [Fintype I] (c : I → Bool) :
    ∃ y : G, ∀ i, P.left i*y*(P.left i)⁻¹ = if c i then t*y else y := by
  obtain ⟨y,q⟩ := P.selected (Finset.univ.filter (fun i => c i))
  exact ⟨y,fun i => by simpa using q i⟩

def map {V : Type*} [Group V] (π : G →* V) : Pairs (π t) I where
  left i := π (P.left i)
  right i := π (P.right i)
  lt i := (P.lt i).map π
  rt i := (P.rt i).map π
  pair i := by rw [←map_commutatorElement,P.pair]
  apart i j e := (P.apart i j e).map π

end Pairs

end QIso.Cross
