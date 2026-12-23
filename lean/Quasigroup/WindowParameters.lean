import Quasigroup.WindowIteration

/-! Explicit logarithms, ceilings and powers of two used in §6. -/
noncomputable section
set_option autoImplicit false
namespace QIso.Entropy.Window
open Law Prob

def lg (x : ℕ) := ⌈Real.logb 2 (x:ℝ)⌉₊
def countScale (K : ℝ) : ℕ := 1+⌈K⌉₊
def complexity (p : ℕ) (K : ℝ) := lg p + lg (2*countScale K)
def budget (p : ℕ) (K : ℝ) := countScale K * complexity p K
def limit (p : ℕ) (K : ℝ) := 2^34 * budget p K
def sampleSize (L B : ℕ) := ⌈(2^28:ℝ)*B/L⌉₊

theorem lg_ge {p : ℕ} (hp : 2 ≤ p) : 1 ≤ Real.logb 2 p := by
  have he := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (by norm_num : (0:ℝ)<2)
    (show (2:ℝ) ≤ p by exact_mod_cast hp)
  rwa [Real.logb_self_eq_one (by norm_num)] at he

theorem lg_pos {p : ℕ} (hp : 2 ≤ p) : 1 ≤ lg p :=
  Nat.ceil_pos.mpr (lt_of_lt_of_le zero_lt_one (lg_ge hp))

theorem lg_cover {p : ℕ} (hp : 2 ≤ p) : p ≤ 2^(lg p) := by
  have e := (Real.logb_le_iff_le_rpow (by norm_num : (1:ℝ)<2)
    (show 0 < (p:ℝ) by exact_mod_cast (by omega : 0 < p))).mp
    (Nat.le_ceil (Real.logb 2 p))
  rw [Real.rpow_natCast] at e
  unfold lg
  exact_mod_cast e

theorem lg_interval {p : ℕ} (hp : 2 ≤ p) :
    Real.logb 2 p ≤ lg p ∧ (lg p:ℝ) ≤ 2*Real.logb 2 p := by
  have h := lg_ge hp
  exact ⟨Nat.le_ceil _,by unfold lg; linarith [Nat.ceil_lt_add_one (show 0 ≤ Real.logb 2 p by linarith)]⟩

theorem sample_len {L B : ℕ} (hL : 1 ≤ L) (hB : 1 ≤ B) :
    0 < sampleSize L B ∧
    (2^28:ℝ)*B ≤ (sampleSize L B:ℝ)*L ∧
    (sampleSize L B:ℝ)*L ≤ (2^28:ℝ)*B + L := by
  have hl : 0 < (L:ℝ) := by exact_mod_cast hL
  have hb : 0 < (B:ℝ) := by exact_mod_cast hB
  unfold sampleSize
  refine ⟨Nat.ceil_pos.mpr (by positivity),(div_le_iff₀ hl).mp (Nat.le_ceil _),?_⟩
  have h := Nat.ceil_lt_add_one (show 0 ≤ (2^28:ℝ)*B/L by positivity)
  have k := mul_lt_mul_of_pos_right h hl
  rw [add_mul,div_mul_cancel₀ _ hl.ne',one_mul] at k
  exact k.le

theorem sample_mass {p B : ℕ} (hp : 2 ≤ p) (hB : lg p ≤ B) :
    (2^27:ℝ)*B ≤ (sampleSize (lg p) B:ℝ)*Real.logb 2 p ∧
    (sampleSize (lg p) B:ℝ)*Real.logb 2 p ≤ (2^29:ℝ)*B := by
  obtain ⟨l,u⟩ := lg_interval hp
  obtain ⟨_,lo,hi⟩ := sample_len (lg_pos hp) ((lg_pos hp).trans hB)
  have h := Nat.cast_nonneg (α := ℝ) (sampleSize (lg p) B)
  have h' : (lg p:ℝ) ≤ B := by exact_mod_cast hB
  exact ⟨by linarith [mul_le_mul_of_nonneg_left u h],
    by linarith [mul_le_mul_of_nonneg_left l h,Nat.cast_nonneg (α := ℝ) B]⟩

theorem digit_cap {L B : ℕ} (hL : 1 ≤ L) (hB : L ≤ B) :
    12 * (sampleSize L B+1) * L ≤ 2^34 * B := by
  have h := (sample_len hL (hL.trans hB)).2.2
  have hn : sampleSize L B * L ≤ 2^28 * B + L := by exact_mod_cast h
  rw [mul_assoc,add_mul,one_mul]
  omega

theorem penalty_range {t E : ℕ} (ht : t ≤ 2^28*(2^E*2^E)+1) (he : 1 ≤ E) :
    1 ≤ penaltySize t ∧ penaltySize t ≤ 1024*(E:ℝ) := by
  let x := 4*(t:ℝ)+4
  have hx : 1 < x := by unfold x; linarith [Nat.cast_nonneg (α := ℝ) t]
  have lo : (1:ℝ) ≤ ⌈Real.logb 2 x⌉₊ := by
    exact_mod_cast Nat.ceil_pos.mpr (Real.logb_pos (by norm_num) hx)
  have ht' : 4*t+4 ≤ 2^(32+(E+E)) := by
    rw [pow_add,pow_add]
    have h : 0 < 2^E * 2^E := by positivity
    omega
  have hi : x ≤ (2:ℝ)^(32+(E+E)) := by unfold x; exact_mod_cast ht'
  have h := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (by linarith : 0<x) hi
  rw [Real.logb_pow,Real.logb_self_eq_one (by norm_num),mul_one] at h
  have he' : (1:ℝ) ≤ E := by exact_mod_cast he
  have hm : (⌈Real.logb 2 x⌉₊ : ℝ) ≤ (↑(32+(E+E):ℕ):ℝ) :=
    Nat.cast_le.mpr (Nat.ceil_le.mpr h)
  push_cast at hm
  change 1 ≤ 20*(⌈Real.logb 2 x⌉₊ : ℝ) ∧ 20*(⌈Real.logb 2 x⌉₊ : ℝ) ≤ _
  constructor <;> linarith

theorem penalty_scale {L a E : ℕ} (hl : 1 ≤ L) (ha : 1 ≤ a)
    (he : E = lg (2*a)) :
    1 ≤ penaltySize (sampleSize L (a*(L+E))) ∧
      penaltySize (sampleSize L (a*(L+E))) ≤ 1024*(E:ℝ) := by
  have h : 2 ≤ 2*a := by omega
  have h₁ : 1 ≤ E := he.symm ▸ lg_pos h
  have h₂ : a ≤ 2^E := by rw [he]; exact le_trans (by omega) (lg_cover h)
  have h₃ : 1+E ≤ 2^E := by rw [add_comm]; exact Nat.lt_two_pow_self
  have h₄ : L+E ≤ L*(1+E) := by
    rw [mul_add,mul_one]
    exact Nat.add_le_add_left (Nat.le_mul_of_pos_left _ hl) _
  have hl' : 0 < (L:ℝ) := by exact_mod_cast hl
  apply penalty_range _ h₁
  have hlen : a*(L+E) ≤ (2^E*2^E)*L := by
    rw [mul_assoc,mul_comm (2^E) L]
    exact Nat.mul_le_mul h₂ (h₄.trans (Nat.mul_le_mul_left L h₃))
  unfold sampleSize
  apply Nat.ceil_le.mpr
  apply (div_le_iff₀ hl').mpr
  have hk : (2^28:ℕ)*(a*(L+E)) ≤ (2^28*(2^E*2^E)+1)*L := by
    rw [add_mul, mul_assoc (2^28) (2^E*2^E) L]
    exact le_trans (Nat.mul_le_mul_left _ hlen) (Nat.le_add_right _ _)
  exact_mod_cast hk

theorem contract_scale {L a E : ℕ} (hl : 1 ≤ L) (ha : 1 ≤ a)
    (he : E = lg (2*a)) :
    1026*((L:ℝ)+Real.logb 2 (2^29*(a*(L+E:ℝ))+2)) ≤ 2^28*(L+E:ℝ) := by
  have h₂ : a ≤ 2^E := by rw [he]; exact le_trans (by omega) (lg_cover (by omega : 2 ≤ 2*a))
  have h₃ : L+E ≤ 2^(L+E) := Nat.lt_two_pow_self.le
  have h₄ : 2^29*(a*(L+E))+2 ≤ 2^(30+(E+(L+E))) := by
    rw [pow_add,pow_add]
    have h := Nat.mul_le_mul h₂ h₃
    have h' : 0 < 2^E * 2^(L+E) := by positivity
    omega
  have h : 2^29*((a:ℝ)*(L+E:ℝ))+2 ≤ (2:ℝ)^(30+(E+(L+E))) := by exact_mod_cast h₄
  have e := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (by positivity) h
  rw [Real.logb_pow,Real.logb_self_eq_one (by norm_num),mul_one] at e
  push_cast at e
  have h₁ : 1 ≤ (L:ℝ) := by exact_mod_cast hl
  linarith [Nat.cast_nonneg (α := ℝ) E]

end QIso.Entropy.Window
