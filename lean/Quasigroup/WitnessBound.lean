import Quasigroup.PrefixLoss

/-! Uniform numerical slack, closure-size estimates, and the final
half-density assertion for the orbit predicates. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Geometry
open Finset Prefix
universe v
variable {u k p C s m : ℕ}

theorem price_bound (small : u+k ≤ p) : price u k ≤ p^2 := by
  have e : k*(k+1)/2 ≤ k*k := by
    have h : k ≤ k^2 := Nat.le_self_pow (by decide) _
    rw [pow_two] at h
    rw [mul_add,mul_one]
    omega
  calc
    _ ≤ (u+k)*k := by unfold price; rw [add_mul]; omega
    _ ≤ p^2 := by rw [pow_two]; exact Nat.mul_le_mul small (by omega)

theorem density_slack (hC : 2 ≤ C) (hs : 1 ≤ s) (h : p^2 ≤ s) (len : u+k ≤ p)
    (hm : (C*s)^(100*s) ≤ m) :
    2*C^(price u k)*(k*C^s) ≤ m := by
  have cap := (price_bound len).trans h
  have h₀ : C ≤ C*s := Nat.le_mul_of_pos_right _ hs
  have hk : k ≤ s := by have := Nat.le_self_pow (n := 2) (by decide) p; omega
  calc
    _ = (2*k) * C^(price u k+s) := by rw [pow_add]; ring
    _ ≤ (C*s)^1 * (C*s)^(price u k+s) :=
      Nat.mul_le_mul (by rw [pow_one]; exact Nat.mul_le_mul hC hk) (Nat.pow_le_pow_left h₀ _)
    _ ≤ (C*s)^(100*s) := by rw [← pow_add]; exact Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ m := hm

namespace Stable
variable {X : Type v} [DecidableEq X] {A : Finset X} {D : Stable A s} {n l : ℕ}
    {S E : Finset (↥A)} {f : List (↥A) → Prop}
    {q L : List (↥A)} (cap : n ≤ s)

def Bounded (D : Stable A s) (C : ℕ) : Prop :=
  ∀ T : Finset X, T.card ≤ s → (D.F T).card ≤ C^(T.card+1)

theorem small_span (bounded : D.Bounded C) (size : S.card < n) :
    tally ((D.restricted n cap).rank.Has S) ≤ C^(S.card+1) := by
  have lo : tally ((D.restricted n cap).rank.Has S) ≤ (D.F (S.image Subtype.val)).card := by
    apply card_le_card_of_injOn Subtype.val _ Subtype.val_injective.injOn
    intro i hi
    exact (D.has_iff cap size).mp (mem_filter.mp hi).2
  apply lo.trans
  have he := card_image_of_injective S Subtype.val_injective
  exact (bounded _ (he.le.trans (size.le.trans cap))).trans_eq (by rw [he])

/-- The literal fixed-point rule for the third update. -/
def Captured (D : Stable A s) (C u l : ℕ) (S : Finset (↥A)) (f : List (↥A) → Prop) : Prop :=
  ∀ (q : List (↥A)) (i : ℕ), q.length+i+1 = l → ¬ live C u f (i+1) q →
    ∀ x, live C u f i (x::q) → x.val ∈ D.F ((q.toFinset ∪ S).image Subtype.val)

theorem captures (hc : D.Captured C u l S f) (len : S.card+l ≤ n) :
    Captures C u l (D.restricted n cap).rank S f := by
  intro t i h small x live'
  apply (D.has_iff cap ?_).mpr (hc t i h small x live')
  have := card_union_le t.toFinset S
  have := t.toFinset_card_le
  omega

theorem many_trials (hC : 2 ≤ C) (hs : 1 ≤ s) (big : (C*s)^(100*s) ≤ A.card)
    (size : p^2 ≤ s) (arity : u+l ≤ p) (bounded : D.Bounded C) (hc : D.Captured C u l S f)
    (len : S.card+l ≤ n) (fit : E.card + L.length ≤ n)
    (length : q.length + L.length = l) (h : f (L ++ q))
    (fresh : (D.restricted n cap).rank.Adds (q.toFinset ∪ S) L) :
    A.card^L.length ≤ 2 * C^(price (u+q.length) L.length) *
      remaining (D.restricted n cap).rank E f q L.length := by
  rw [← Fintype.card_coe]
  apply many (K := C^s) (backwards (captures cap hc len) length h fresh)
  · intro T ht
    apply (small_span cap bounded (ht.trans_le fit)).trans
    exact Nat.pow_le_pow_right (by omega) (ht.trans_le (fit.trans cap))
  · rw [Fintype.card_coe]
    exact (pow_pos (Nat.mul_pos (by omega : C > 0) hs) _).trans_le big
  · rw [Fintype.card_coe]
    exact density_slack hC hs size (by omega) big

end Stable
end QIso.Geometry
