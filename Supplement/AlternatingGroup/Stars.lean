import Quasigroup.AltSimple

/-!
# Three-cycles on a fixed ordered pair

The cycles with a common directed edge have two uses. They generate
the whole alternating group, and the product of two distinct members
is an involution. The latter property will recover the edge after an
automorphism.
-/
noncomputable section
set_option autoImplicit false
namespace QIso.Supplement.AltAction
open Equiv Perm Subgroup Finset
universe u
variable {I : Type u} [Fintype I] [DecidableEq I] {a b : I}

def rest (a b : I) := ({a,b} : Finset I)ᶜ

theorem mem_rest {i : I} : i ∈ rest a b ↔ i ≠ a ∧ i ≠ b := by
  simp [rest]

theorem rest_card (ab : a ≠ b) : (rest a b).card = Fintype.card I - 2 := by
  simp [rest,card_compl,ab]
  omega

omit [DecidableEq I] in
theorem edge (h : 5 ≤ Fintype.card I) : ∃ a b : I, a ≠ b := by
  letI := Fintype.one_lt_card_iff_nontrivial.mp (by omega : 1 < Fintype.card I)
  exact exists_pair_ne I

theorem third (ab : a ≠ b) (h : 5 ≤ Fintype.card I) : Nonempty ↥(rest a b) := by
  apply Finset.nonempty_coe_sort.mpr
  rw [← Finset.card_pos,rest_card ab]
  omega

def spoke (ab : a ≠ b) (i : rest a b) : alternatingGroup I :=
  ⟨swap b a * swap b i.val,
    (isThreeCycle_swap_mul_swap_same ab.symm (mem_rest.mp i.property).2.symm
      (mem_rest.mp i.property).1.symm).mem_alternatingGroup⟩

variable (ab : a ≠ b) (i j : rest a b)

theorem three : (spoke ab i).val.IsThreeCycle :=
  isThreeCycle_swap_mul_swap_same ab.symm (mem_rest.mp i.property).2.symm
    (mem_rest.mp i.property).1.symm

theorem first : (spoke ab i).val a = b := by
  rw [spoke,mul_apply,swap_apply_of_ne_of_ne ab (mem_rest.mp i.property).1.symm,swap_apply_right]

theorem second : (spoke ab i).val b = i.val := by
  obtain ⟨x,y⟩ := mem_rest.mp i.property
  rw [spoke,mul_apply,swap_apply_left,swap_apply_of_ne_of_ne y x]

theorem last : (spoke ab i).val i.val = a := by
  rw [spoke,mul_apply,swap_apply_right,swap_apply_left]

theorem fixed {x : I} (xa : x ≠ a) (xb : x ≠ b) (xi : x ≠ i.val) :
    (spoke ab i).val x = x := by
  rw [spoke,mul_apply,swap_apply_of_ne_of_ne xb xi,swap_apply_of_ne_of_ne xb xa]

omit [Fintype I] in
theorem swap_center {c d : I} (dc : d ≠ c) (db : d ≠ b) :
    swap b c * swap b d * swap b c = swap c d := by
  rw [mul_swap_eq_swap_mul (swap b c) b d,swap_apply_left,swap_apply_of_ne_of_ne db dc,mul_assoc,
    swap_mul_self,mul_one]

theorem product (ij : i ≠ j) :
    (spoke ab i * spoke ab j)^2 = 1 := by
  have ji : j.val ≠ i.val := fun e => ij (Subtype.ext e.symm)
  obtain ⟨x,y⟩ := mem_rest.mp j.property
  apply Subtype.ext
  change ((swap b a * swap b i.val) * (swap b a * swap b j.val))^2 = (1 : Perm I)
  rw [←mul_assoc,swap_center (mem_rest.mp i.property).1 (mem_rest.mp i.property).2,sq,
    ←mul_assoc, mul_swap_eq_swap_mul (swap a i.val) b j.val,
    swap_apply_of_ne_of_ne ab.symm (mem_rest.mp i.property).2.symm,
    swap_apply_of_ne_of_ne x ji,mul_assoc (swap b j.val) (swap a i.val) (swap a i.val),swap_mul_self,mul_one,swap_mul_self]

end QIso.Supplement.AltAction
