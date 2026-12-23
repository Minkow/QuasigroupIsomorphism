import Quasigroup.RootChain
import Mathlib.FieldTheory.Finite.Trace

/-! For a field extension of degree b, the norm exponent is
congruent to b modulo the order of the base-field units. -/
set_option autoImplicit false
namespace QIso.SmallRoots
universe u
variable {G : Type u} [Group G]

def geometric (q b : ℕ) := ∑ i ∈ Finset.range b, q ^ i

theorem order {q : ℕ} (hq : 1 ≤ q) (b : ℕ) :
    (q-1)*geometric q b = q^b-1 := by
  have h := geom_sum_mul_add (q-1) b
  rw [Nat.sub_add_cancel hq] at h
  rw [geometric,Nat.mul_comm,← h,Nat.add_sub_cancel]

theorem mod {q : ℕ} (hq : 1 ≤ q) (b : ℕ) :
    geometric q b ≡ b [MOD q-1] := by
  have h : 1 ≡ q [MOD q-1] := (Nat.modEq_iff_dvd' hq).mpr dvd_rfl
  induction b with
  | zero => simp [geometric, Nat.ModEq]
  | succ b ih =>
    have p := h.symm.pow b
    rw [one_pow] at p
    rw [geometric,Finset.sum_range_succ]
    exact ih.add p

theorem degree {q b : ℕ} (hq : 1 ≤ q) (hb : 0 < b) :
    (geometric q b).gcd (q-1) ≤ b := by
  rw [(mod hq b).gcd_eq]
  exact Nat.le_of_dvd hb (Nat.gcd_dvd_left _ _)

def extract (root : ℕ → G → G) (q b : ℕ) (x : G) : G × List ℕ :=
  let r := geometric q b
  run root (q-1) r.log2 (q-1) r x

theorem extract_ok [Finite G] [IsCyclic G] {q b : ℕ} (hq : 1 ≤ q) (hb : 0 < b)
    (size : Nat.card G = q^b-1) {root : ℕ → G → G} (check : RootTest b root)
    (x : G) (h : x^(q-1) = 1) :
    Valid b (geometric q b).log2 (geometric q b) x (extract root q b x) :=
  chain check _ (size.trans (order hq b).symm) Nat.lt_log2_self (degree hq hb)
    ⟨1,by rw [pow_one]⟩ x h

end QIso.SmallRoots
