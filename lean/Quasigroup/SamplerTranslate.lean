import Quasigroup.SamplerRare

/-! A single translated list must hit any dense set often, even when its entries repeat. -/
set_option autoImplicit false
namespace QIso.Sampler
open Finset
universe u v w t
variable {X : Type u} [AddCommGroup X] [DecidableEq X] [Fintype X]
  {xs : List X} {F : Finset (Finset X)} {A : Finset X} {b : ℕ}

def shift (a : X) (P : List X) := P.map fun x => x + a

theorem sum_shift (A : Finset X) (P : List X) :
    (∑ a : X, hits A (shift a P)) = P.length*A.card := by
  induction P with
  | nil => simp [shift,hits]
  | cons x P ih =>
    have z := Equiv.sum_comp (Equiv.addLeft x) (fun t => if t ∈ A then (1:ℕ) else 0)
    simp only [Equiv.coe_addLeft] at z
    conv_rhs at z => rw [sum_boole,filter_mem_eq_inter,univ_inter,Nat.cast_id]
    rw [List.length_cons,add_one_mul]
    have u : ∀ a, hits A (shift a (x::P)) =
        hits A (shift a P) + (if x+a ∈ A then 1 else 0) := fun a => hit A (x+a) _
    simp_rw [u]
    rw [sum_add_distrib,ih,z]

theorem many (xs : List X) (F : Finset (Finset X)) (dense : Fintype.card X ≤ b*A.card) :
    ∃ a, 2*bits F.card ≤ hits A (shift a (sample b xs F)) := by
  by_contra! h
  have p := sum_lt_sum_of_nonempty univ_nonempty
    (f := fun a => hits A (shift a (sample b xs F))) (g := fun _ => 2*bits F.card)
    fun a _ => h a
  rw [sum_shift,size,sum_const,card_univ,smul_eq_mul] at p
  exact p.not_ge (calc
    _ ≤ b*A.card*(2*bits F.card) := Nat.mul_le_mul_right _ dense
    _ = _ := by ring)

omit [Fintype X] in
theorem compare {S : Finset X} {P : List X} {a : X}
    (h : ∀ x ∈ P, x+a ∈ A → x ∈ S) :
    hits A (shift a P) ≤ hits S P := by
  induction P with
  | nil => simp [hits,shift]
  | cons x P ih =>
    change hits A ((x+a)::shift a P) ≤ _
    rw [hit,hit]
    refine Nat.add_le_add (ih (fun y hy => h y (List.mem_cons_of_mem _ hy))) ?_
    split
    · next hx => rw [if_pos (h x (List.mem_cons_self) hx)]
    · exact Nat.zero_le _

end QIso.Sampler

