import Supplement.IndexArithmetic

/-!
# Charging successive centralizers

The measure is the dimension of the algebra spanned by the remaining
subgroup. A small factor of algebra dimension a costs at most q^(6a)
and divides the available dimension by at least a. A large factor is
handled separately, with the centralizer bounded in the original group.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Index
open Subgroup Moving
universe v
variable {q d : ℕ} {P : Type v} [Group P]

def Cheap (P : Type v) [Group P] (M : ℕ) :=
  ∃ R : Subgroup P, R.Normal ∧ Quasi R ∧ R.index ≤ M^5

def Progress (H : Subgroup P) (q d : ℕ) (size : Subgroup P → ℕ) : Prop :=
  ∀ K : Subgroup P, K.Normal → K ≤ H → q < Nat.card K →
    ∃ (D : Subgroup P) (a : ℕ), D.Normal ∧ D ≤ H ∧ 2 ≤ a ∧ a ≤ d ∧
      a * size D ≤ size K ∧ Nat.card K ≤ q^(6*a) * Nat.card D

variable {H : Subgroup P} {size : Subgroup P → ℕ}

theorem chain (positive : ∀ K ≤ H, 0 < size K)
    (step : Progress H q d size) (K : Subgroup P) (n : K.Normal) (sub : K ≤ H) :
    ∃ l : List ℕ, (∀ a ∈ l, 2 ≤ a ∧ a ≤ d) ∧ l.prod ≤ size K ∧
      Nat.card K ≤ q^(6*l.sum+1) := by
  generalize eq : size K = b
  induction b using Nat.strong_induction_on generalizing K with
  | h b ih =>
    by_cases z : Nat.card K ≤ q
    · refine ⟨[],by simp,?_,by simpa using z⟩
      simpa [←eq] using (positive K sub)
    obtain ⟨D,a,t,u,lo,hi,e,f⟩ := step K n sub (lt_of_not_ge z)
    obtain ⟨l,ok,p,g⟩ := ih (size D) (by nlinarith [positive D u]) D t u rfl
    refine ⟨a::l,?_,?_,?_⟩
    · simpa only [List.forall_mem_cons] using And.intro (And.intro lo hi) ok
    · rw [List.prod_cons,←eq]
      exact (Nat.mul_le_mul_left _ p).trans e
    rw [List.sum_cons,mul_add,add_assoc,pow_add]
    exact f.trans (Nat.mul_le_mul_left _ g)

theorem large_step_required (hq : 2 ≤ q) (hd : 0 < d)
    (normal : H.Normal) (index : H.index ≤ q) (cap : size H ≤ d^2)
    (positive : ∀ K ≤ H, 0 < size K) (step : Progress H q d size)
    (big : (q^d)^40 < Nat.card P) : False := by
  obtain ⟨l,ok,p,e⟩ := chain positive step H normal le_rfl
  have b := total hd ok (p.trans cap)
  have c := Nat.mul_le_mul index e
  rw [index_mul_card,←pow_succ'] at c
  rw [←pow_mul] at big
  exact big.not_ge (c.trans (Nat.pow_le_pow_right (by omega) (by omega)))

theorem discard (hq : 2 ≤ q) (hd : 0 < d) (index : H.index ≤ q)
    (big : (q^d)^40 < Nat.card P) {D : Subgroup P} (small : Nat.card D ≤ q^d)
    (cost : Nat.card H ≤ q^(24*d) * Nat.card D) : False := by
  have e := Nat.mul_le_mul index (cost.trans (Nat.mul_le_mul_left _ small))
  rw [index_mul_card,←pow_add,←pow_succ'] at e
  rw [←pow_mul] at big
  exact big.not_ge (e.trans (Nat.pow_le_pow_right (by omega) (by omega)))

theorem afford (hq : 2 ≤ q) (hd : 0 < d) (index : H.index ≤ q)
    {D : Subgroup P} (small : Nat.card D ≤ q^d) {s : ℕ}
    (cost : Nat.card H ≤ (s * q^d) * Nat.card D) : Nat.card P ≤ (q^d)^5 * s := by
  have e := Nat.mul_le_mul index (cost.trans (Nat.mul_le_mul_left _ small))
  rw [index_mul_card] at e
  refine e.trans ?_
  rw [show q * (s * q^d * q^d) = q^(d+d+1) * s by rw [pow_succ,pow_add]; ring,←pow_mul]
  exact Nat.mul_le_mul_right s (Nat.pow_le_pow_right (by omega) (by omega))

end QIso.Supplement.Index
