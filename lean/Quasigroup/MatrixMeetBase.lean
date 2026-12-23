import Quasigroup.MatrixMeetAction

/-! A base of length twice the total prime-field dimension on the original pair. The summands may have distinct characteristics. -/
noncomputable section
set_option autoImplicit false
open scoped Classical TensorProduct
namespace QIso.MatrixMeet
open Carry BlockTest Tensor Gluing Short Schreier Glue
universe u v w z
open Wiring
variable {I : Type v} (A : I → Axis.{u})
attribute [local instance] double
variable {d : ℕ}

def atSlot (i : I) : Both A →* Pair (A i) where
  toFun g := (g.1 i,g.2 i)
  map_one' := rfl
  map_mul' _ _ := rfl

def pad (i : I) (v : Local (A i)) : Globe A :=
  (Function.update 0 i v.1,Function.update 0 i v.2)

def read (i : I) (v : Globe A) : Local (A i) := (v.1 i,v.2 i)

theorem read_pad (i : I) (v : Local (A i)) : read A i (pad A i v) = v := by
  simp [read,pad]

theorem equivariant (i : I) (g : Both A) (x : Globe A) :
    read A i (g • x) = atSlot A i g • read A i x := rfl

variable [Fintype I]

def base : List (Globe A) :=
  (Finset.univ : Finset I).toList.flatMap fun i =>
    (smallBase (A i)).map (pad A i)

theorem base_ok : Sims.Base (⊤ : Subgroup (Both A)) (base A) := by
  intro g _ h
  have e (i : I) : atSlot A i g = 1 := by
    apply smallOK (A i) _ (Subgroup.mem_top _)
    intro x hx
    have q := h (pad A i x) (List.mem_flatMap.mpr ⟨i,by simp,List.mem_map.mpr ⟨x,hx,rfl⟩⟩)
    simpa only [equivariant,read_pad] using congrArg (read A i) q
  exact Prod.ext (funext fun i => congrArg Prod.fst (e i)) (funext fun i => congrArg Prod.snd (e i))

theorem base_length : (base A).length = 2*∑ i, (A i).dim := by
  simp [base,List.length_flatMap,smallLength,Finset.sum_map_toList,
    Finset.mul_sum]

theorem dimensions_le (v : Nat.card (Tuple A) ≤ 2^d) : ∑ i, (A i).dim ≤ d := by
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  apply le_trans _ v
  rw [Tuple,Nat.card_pi,← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_le_prod' fun i _ => (Nat.pow_le_pow_left (A i).prime.two_le _).trans_eq
    (A i).size.symm

theorem slot_size (i : I) : Nat.card (A i).V ≤ Nat.card (Tuple A) :=
  Nat.card_le_card_of_injective (fun v => (Function.update (0 : Tuple A) i v))
    (fun x y h => by simpa using congrFun h i)

end QIso.MatrixMeet

