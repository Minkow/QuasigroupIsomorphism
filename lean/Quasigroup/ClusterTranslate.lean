import Quasigroup.ClusterBox

/-! Give each slope its own translation of the same array. This costs one extra input per slope and only the first moment. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Cluster
open Finset
universe u v w t s i j
variable {X : Type u} [AddCommGroup X] {Y : Type v} [AddCommGroup Y]
variable {I : Type w} [Fintype I] {J : Type t} [Fintype J]
  {p : ℕ} [Fact p.Prime] [Module (ZMod p) Y]
  {B : I → X →+ Y} {R : ℕ}
variable [Fintype X] {b : ℕ}

def kept {T : Type s} [Fintype T] (S : Finset X) (f : T → X) (a : X) :=
  univ.filter fun v => a + f v ∈ S

theorem count_kept {T : Type s} [Fintype T] (S : Finset X) (f : T → X) :
    (∑ a : X, (kept S f a).card) = Fintype.card T * S.card := by
  have h (a : X) : (kept S f a).card = ∑ v, if a + f v ∈ S then (1:ℕ) else 0 := by
    rw [sum_boole,Nat.cast_id]
    rfl
  have z (v : T) : (∑ a, if a + f v ∈ S then (1:ℕ) else 0) = S.card := by
    refine (Equiv.sum_comp (Equiv.addRight (f v))
      (fun t => if t ∈ S then (1:ℕ) else 0)).trans ?_
    rw [sum_boole,filter_mem_eq_inter,univ_inter,Nat.cast_id]
  simp_rw [h]
  rw [sum_comm]
  simp_rw [z]
  rw [sum_const,card_univ,smul_eq_mul]

theorem translate {T : Type s} [Fintype T] (S : Finset X) (f : T → X)
    (dense : Fintype.card X ≤ b*S.card) :
    ∃ a, Fintype.card T ≤ b*(kept S f a).card := by
  by_contra! h
  have a := sum_lt_sum_of_nonempty (s := univ) (f := fun a => b*(kept S f a).card)
    (g := fun _ => Fintype.card T) univ_nonempty (fun a _ => h a)
  rw [← mul_sum,count_kept,sum_const,card_univ,smul_eq_mul] at a
  exact a.not_ge ((Nat.mul_le_mul_right (Fintype.card T) dense).trans_eq (by ring))

omit [Fintype I] in
theorem shifts (S : I → Finset X) (dense : ∀ i, Fintype.card X ≤ b*(S i).card)
    (x : J → X) (p : ℕ) [Fact p.Prime] :
    ∃ a : I → X, ∀ i, p^Fintype.card J ≤ b*(kept (S i) (box (p := p) x) (a i)).card := by
  choose a u using fun i => translate (S i) (box (p := p) x) (dense i)
  exact ⟨a,fun i => by simpa only [Fintype.card_fun,ZMod.card] using u i⟩

end QIso.Cluster

