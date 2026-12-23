import Quasigroup.CarryAxes
import Quasigroup.CarryHit

/-! A visible action and all retained changes of basis have a joint order bound determined just by the table size and the total matrix bits. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Carry
open Finset Equiv Geometry Follow Factors
universe u v w t
variable {α G Γ Λ : Type u} [Group G] [Group Γ] [Group Λ]
  [Fintype α] {P Q : Table α} {H H' : Stage P} {K K' : Stage Q}
  {m n z k : ℕ} {b : ℝ} {A B : Subgroup (Perm α)}

variable [Nonempty α]
theorem point_bits (P : Table α) (ρ : G →* Perm α) (inj : Function.Injective ρ)
    (pres : ∀ g, P.Iso P (ρ g)) :
    bits G ≤ (Real.logb 2 (Fintype.card α)+1)*Real.logb 2 (Fintype.card α) := by
  letI := Finite.of_injective _ inj
  let x := Classical.arbitrary α
  obtain ⟨R,e,v⟩ := P.root_count {x}
  rw [card_singleton,mul_one] at v
  let J := {x} ∪ R
  let code := fun (g : G) (a : ↥J) => ρ g a.val
  have inside : Function.Injective code := by
    intro g h t
    apply inj
    let E := {y | ρ g y = ρ h y}
    have c : P.Closed E := by
      intro a b i j
      change ρ g (P.mul a b) = ρ h (P.mul a b)
      rw [pres g,pres h]
      exact congrArg₂ _ i j
    have sub : (↑J : Set α) ⊆ E := fun y i => congrFun t ⟨y,i⟩
    ext a
    apply P.gen_le c sub
    rw [← Table.in_generated]
    unfold J
    rw [e]
    exact mem_univ _
  have q := Nat.card_le_card_of_injective _ inside
  rw [Nat.card_fun,Nat.card_eq_fintype_card (α := α),
    Nat.card_eq_fintype_card (α := ↥J),Fintype.card_coe] at q
  have u := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2)
    (Nat.cast_pos.mpr Nat.card_pos) (Nat.cast_le.mpr q)
  rw [Nat.cast_pow,Real.logb_pow] at u
  have cost := (logCount_two R.card).symm.trans_le (logCount_mono v)
  have d : J.card ≤ R.card+1 := (card_union_le _ _).trans (by rw [card_singleton,add_comm])
  refine u.trans (mul_le_mul_of_nonneg_right ?_ (logCount_nonneg _))
  exact (Nat.cast_le.mpr d).trans (by push_cast; linarith)

omit [Nonempty α] in
theorem Hit.bits {o : Sheet H K} (a : Hit o) :
    Factors.bits a.group ≤ (H.level + 1)*H.level := by
  haveI : Nonempty ↥H.S := H.present.to_subtype
  have p := point_bits (P.restrict H.closed) (o.action a.record) (o.faithful a.record)
    (fun g => o.automorphisms a.record ⟨g,rfl⟩)
  rw [Fintype.card_coe] at p
  exact p

end QIso.Carry

