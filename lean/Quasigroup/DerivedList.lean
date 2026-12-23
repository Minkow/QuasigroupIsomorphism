import Quasigroup.NormalSaturation
import Quasigroup.CentralWeight

/-! The normal closure of the pairwise commutators of generators
gives one derived step for a normal subgroup. -/
set_option autoImplicit false
namespace QIso.NormalList
open Subgroup Schreier Short
universe u
variable {G : Type u} [Group G] {S T U : List G} {member : G → List G → Bool}
    (ok : ∀ g L, member g L = true ↔ g ∈ groupOf L)

open Separation

def pairs (T : List G) := T.flatMap fun x => T.map fun y => ⁅x,y⁆

theorem pair_count (T : List G) : (pairs T).length = T.length^2 := by
  simp [pairs,List.length_flatMap,List.sum_replicate,pow_two]

theorem in_pairs {x y : G} (a : x ∈ T) (b : y ∈ T) : ⁅x,y⁆ ∈ pairs T :=
  List.mem_flatMap.mpr ⟨x,a,List.mem_map.mpr ⟨y,b,rfl⟩⟩

theorem inside (N : Subgroup G) [N.Normal] (h : ∀ g ∈ pairs T, g ∈ N) :
    ⁅groupOf T,groupOf T⁆ ≤ N := by
  let π := QuotientGroup.mk' N
  let J := π '' {x | x ∈ T}
  have ab : ∀ x ∈ J, ∀ y ∈ J, x*y = y*x := by
    rintro _ ⟨x,a,rfl⟩ _ ⟨y,b,rfl⟩
    apply commutatorElement_eq_one_iff_mul_comm.mp
    rw [←map_commutatorElement]
    exact (QuotientGroup.eq_one_iff _).mpr (h _ (in_pairs a b))
  letI := closureCommGroupOfComm ab
  rw [vanishes,map_commutator,groupOf,MonoidHom.map_closure]
  apply bot_unique
  rw [commutator_le]
  intro x a y b
  apply mem_bot.mpr
  exact commutatorElement_eq_one_iff_mul_comm.mpr
    (congrArg Subtype.val (mul_comm (⟨x,a⟩ : closure J) ⟨y,b⟩))

theorem generated (T : List G) [(groupOf T).Normal] :
    normalClosure {g | g ∈ pairs T} = ⁅groupOf T,groupOf T⁆ := by
  refine le_antisymm (normalClosure_le_normal ?_) (inside _ (fun _ m => subset_normalClosure m))
  intro g m
  obtain ⟨x,a,t⟩ := List.mem_flatMap.mp m
  obtain ⟨y,b,rfl⟩ := List.mem_map.mp t
  exact commutator_mem_commutator (subset_closure a) (subset_closure b)

def derive (member : G → List G → Bool) (S : List G) (b : ℕ) (T : List G) :=
  compute member S (pairs T) b

include ok in
theorem step [Finite G] (gen : groupOf S = ⊤) {b : ℕ} (room : Nat.card G < 2^(b+1))
    (T : List G) [(groupOf T).Normal] :
    groupOf (derive member S b T) = ⁅groupOf T,groupOf T⁆ ∧
      2^(derive member S b T).length ≤ Nat.card G := by
  obtain ⟨t,u⟩ := NormalList.exact ok gen b room (pairs T)
  exact ⟨t.trans (generated T),u⟩

end QIso.NormalList
