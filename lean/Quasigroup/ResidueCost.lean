import Quasigroup.BlockCost
import Quasigroup.ResidueEquivalence
import Quasigroup.IdempotentOrbit

/-! A single faithful representation controls all the lists in the
semisimple answer. The bound counts output elements, not bit operations. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.DirectRadical.Presentation
open Module Congruence Filtration
universe u v w
variable {R : Type u} [Ring R] [Finite R] (D : Presentation R)

theorem components : D.count ≤ Nat.log2 (Nat.card R) := by
  let f := fun (x : Fin D.count → Bool) (i : Fin D.count) => if x i then (1 : D.A i) else 0
  have inj : Function.Injective f := by
    intro x y h
    funext i
    have t := congrFun h i
    cases a : x i <;> cases b : y i <;> simp [f,a,b] at t ⊢
  apply (Nat.le_log2 Nat.card_pos.ne').mpr
  have b := (Nat.card_le_card_of_injective _ inj).trans (Nat.card_le_card_of_surjective _ D.onto)
  simpa [Nat.card_fun] using b

theorem arithmetic {q m N : ℕ} (field : 1 < q) (pos : 0 < m) (fit : q ^ m ≤ N) :
    q ^ m * q ≤ N * N + (N + N * N * N) ∧
      q ^ m + m * m * q ≤ N * N + (N + N * N * N) := by
  have a : q ≤ N := (Nat.le_self_pow pos.ne' q).trans fit
  have b : m ≤ N := (Nat.lt_two_pow_self (n := m)).le.trans ((Nat.pow_le_pow_left field m).trans fit)
  exact ⟨(Nat.mul_le_mul fit a).trans (Nat.le_add_right _ _),
    (Nat.add_le_add fit (Nat.mul_le_mul (Nat.mul_le_mul b b) a)).trans (Nat.le_add_left _ _)⟩

abbrev budget (N : ℕ) := N*N + (N+N*N*N)

variable [StarRing R] {F : Type v} [Field F] {T : Type w} [AddCommGroup T]
    [Module F T] [Finite T] (act : R →+* End F T) (faithful : Function.Injective act)
include faithful

theorem output (h : R) (hs : star h = h) (hu : IsUnit h) :
    (D.start h hs hu).val.number ≤ Nat.log2 (Nat.card R) * budget (Nat.card T) := by
  letI := adjoint (jac R) jac_star
  let e := D.residue
  letI := Transport.move e
  let k := Filtration.cut (jac R) h
  have sk : star k = k := congrArg (Filtration.cut (jac R)) hs
  have calcsize (i : Fin D.count) :=
    arithmetic (Finite.one_lt_card (α := D.K i)) (NeZero.pos (D.size i))
      (column_size act faithful (D.entry i) (D.covers i))
  have bound := StarBlocks.product_bound D.K D.size (e k)
    ((Transport.preserves e k).trans (congrArg e sk)) ((hu.map (Filtration.cut (jac R))).map e)
    (fun _ => budget (Nat.card T)) (fun i => (calcsize i).1) (fun i => (calcsize i).2)
  unfold start
  rw [Transport.number]
  refine bound.trans ?_
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] using
    Nat.mul_le_mul_right (budget (Nat.card T)) D.components

end QIso.DirectRadical.Presentation
