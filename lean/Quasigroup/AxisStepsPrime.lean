import Quasigroup.AxisStepsAssemble

/-! For a module killed by a prime, each strict cut costs at least that prime in cardinality. Thus the subgroup oracle is invoked at most once per ambient position. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.AxisSteps
open Gluing Tensor Short Schreier Glue Subgroup
universe u v w
variable {G : Type u} [Group G] {V : Type v} [AddCommGroup V] [DistribMulAction G V]
    {X : Type w} [AddCommGroup X] [DistribMulAction G X]
    {D E : AddSubgroup V} {p n e b : ℕ}
set_option maxHeartbeats 775000
variable [Fact p.Prime] [Finite V] (tor : ∀ v : V, p • v = 0)
include tor

omit [DistribMulAction G V] in
theorem mass : ∃ d : ℕ, Nat.card V = p^d := by
  letI : Module (ZMod p) V := AddCommGroup.zmodModule tor
  exact ⟨Module.finrank (ZMod p) V,by
    rw [Module.natCard_eq_pow_finrank (K := ZMod p),Nat.card_zmod]⟩

omit [DistribMulAction G V] in
theorem drop (h : D < E) : p*Nat.card D ≤ Nat.card E := by
  obtain ⟨d,hd⟩ := mass (p := p) (fun v : D => by exact Subtype.ext (tor v.val))
  obtain ⟨e,he⟩ := mass (p := p) (fun v : E => by exact Subtype.ext (tor v.val))
  have lt := lt_of_not_ge fun c => h.ne (AddSubgroup.eq_of_le_of_card_ge h.le c)
  rw [hd,he] at lt ⊢
  have le := (Nat.pow_lt_pow_iff_right (Fact.out : p.Prime).one_lt).mp lt
  rw [←pow_succ']
  exact Nat.pow_le_pow_right (Fact.out : p.Prime).pos le

theorem layers (C : Chain G E) : p^C.length ≤ Nat.card E := by
  have step (j : ℕ) (h : j ≤ C.length) : p^j * Nat.card (C.F j) ≤ Nat.card E := by
    induction j with
    | zero => rw [C.top,pow_zero,one_mul]
    | succ j ih =>
      rw [pow_succ,mul_assoc]
      exact (Nat.mul_le_mul_left _ (drop tor (C.gap j h).1)).trans (ih (Nat.le_of_succ_le h))
  exact (Nat.le_mul_of_pos_right _ Nat.card_pos).trans (step _ le_rfl)

theorem fits {I : Type*} [Finite I] (σ : G →* Equiv.Perm I)
    (R : letI := Adic.perm σ (ZMod p); Section G (I → ZMod p) V)
    (C : Chain G (⊤ : AddSubgroup V)) : C.length ≤ Nat.card I := by
  letI := Adic.perm σ (ZMod p)
  have k := layers tor C
  rw [AddSubgroup.card_top] at k
  have j := R.size
  rw [Nat.card_fun,Nat.card_zmod] at j
  exact (Nat.pow_le_pow_iff_right (Fact.out : p.Prime).one_lt).mp (k.trans j)

end QIso.AxisSteps

