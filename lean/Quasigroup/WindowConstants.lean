import Quasigroup.WindowParameters

/-! The numerical schedule, with the original constants of §6. -/
noncomputable section
set_option autoImplicit false
namespace QIso.Entropy.Window
open Prob

theorem numeric {β κ L g b d : ℝ}
    (hb : 1 ≤ b) (hκ : 0 ≤ κ) (hg : 1 ≤ g)
    (hL : L ≤ g) (hkg : g*κ ≤ b) (hβ : β ≤ 1024*g)
    (low : 2^27*b ≤ d) (high : d ≤ 2^29*b) :
    8*(1+κ+4*(β+2)*κ) + d ≤ 2^31*b + κ ∧
    12*(β+2+7*L)*κ ≤ 2^14*b ∧
    1 ≤ d/2-4*(2^14*b) ∧
    4*(2^28*g*κ)+2 ≤ 2^34*b ∧
    2^31*b+2*(2^28*g*κ) ≤ 5*(2^34*b)/32 := by
  have h₁ := mul_le_mul_of_nonneg_right hg hκ
  have h₂ := mul_le_mul_of_nonneg_right hβ hκ
  have h₃ := mul_le_mul_of_nonneg_right hL hκ
  constructor
  · linarith
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith

theorem explicit_schedule {p : ℕ} (hp : 2 ≤ p) {K : ℝ} (hk : 0 ≤ K) :
    Nonempty (Schedule p (limit p K) K) := by
  let L := lg p
  let a := countScale K
  let E := lg (2*a)
  let g := L+E
  let B := a*g
  let t := sampleSize L B
  have hl : 1 ≤ L := lg_pos hp
  have ha : 1 ≤ a := by unfold a countScale; omega
  have hg : L ≤ g := by unfold g; omega
  have hgb : g ≤ B := Nat.le_mul_of_pos_left _ ha
  have hb : 1 ≤ B := (hl.trans hg).trans hgb
  have hb' : (1:ℝ) ≤ B := by exact_mod_cast hb
  have hg' : (1:ℝ) ≤ g := by exact_mod_cast hl.trans hg
  have hl' : (L:ℝ) ≤ g := by exact_mod_cast hg
  have hkg : (g:ℝ)*K ≤ B := by
    have ha' : K ≤ a := by
      unfold a countScale
      push_cast
      linarith [Nat.le_ceil K]
    rw [show B = a*g from rfl, Nat.cast_mul,mul_comm (a:ℝ)]
    exact mul_le_mul_of_nonneg_left ha' (by positivity)
  obtain ⟨ht,_,_⟩ := sample_len hl hb
  obtain ⟨hm,hm'⟩ := sample_mass hp (hg.trans hgb)
  obtain ⟨hf,hf'⟩ := penalty_scale hl ha (rfl : E = lg (2*a))
  have hβ : penaltySize t ≤ 1024*(g:ℝ) :=
    hf'.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.le_add_left E L)) (by norm_num))
  obtain ⟨u,v,w,x,y⟩ := numeric hb' hk hg' hl' hkg hβ hm hm'
  have hc : 1026*((L:ℝ)+Real.logb 2 (2^29*B+2)) ≤ 2^28*(g:ℝ) := by
    unfold B g
    push_cast
    exact contract_scale hl ha (rfl : E = lg (2*a))
  have hlim : (limit p K:ℝ) = 2^34*(B:ℝ) := by
    change (↑(2^34*B:ℕ):ℝ) = _
    push_cast
    norm_num
  exact ⟨{
    L := L
    t := t
    B := 2^14*(B:ℝ)
    n := 2^29*(B:ℝ)
    c := 2^28*(g:ℝ)
    stop := 2^31*(B:ℝ)
    hK := hk
    hc := by positivity
    pos := hl
    exp := lg_cover hp
    ht := ht
    mask := digit_cap hl (hg.trans hgb)
    hb := hf
    spread := u
    budget := v
    hB := by positivity
    hn := by linarith
    dim := hm'
    increase := w
    contract := hc
    pack := by rwa [hlim]
    finish := by rwa [hlim]
  }⟩

theorem limit_lb {p : ℕ} (hp : 2 ≤ p) (K : ℝ) : 6 ≤ limit p K := by
  have ha : 0 < countScale K := by unfold countScale; omega
  have hg : 0 < complexity p K := by
    unfold complexity
    have := lg_pos hp
    omega
  have hb : 0 < budget p K := Nat.mul_pos ha hg
  unfold limit
  omega

end QIso.Entropy.Window
