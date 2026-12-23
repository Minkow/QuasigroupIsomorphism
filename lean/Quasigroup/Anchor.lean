import Quasigroup.LineWeight

/-! Start with any third direction. Two strict ratio failures more
than double the attained number of interior directions. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Geometry.Rank
open Finset
universe u
variable {X : Type u} [DecidableEq X] {R : Rank X} {B : Finset X}
    {b d C l h K : ℕ}

structure Anchor (R : Rank X) (b K : ℕ) where
  base : Finset X
  l : ℕ
  free : R.r base = base.card
  size : base.card+K ≤ b
  positive : 0 < l
  good : R.Thick base l
  ratio : ∀ T, base ⊆ T → R.r T = T.card → T.card ≤ base.card+K →
    ∀ k, R.Thick T k → 2*k ≤ 3*l

def Stop (R : Rank X) (b K : ℕ) := Nonempty (R.Anchor b K)

theorem improve (no : ¬R.Stop b K) (free : R.r B = B.card) (size : B.card+K ≤ b)
    (hl : 0 < l) (good : R.Thick B l) :
    ∃ T : Finset X, R.r T = T.card ∧ T.card ≤ B.card+K ∧ ∃ k, R.Thick T k ∧ 3*l < 2*k := by
  by_contra! impossible
  exact no ⟨⟨B,l,free,size,hl,good,fun T _ f s => impossible T f s⟩⟩

theorem double_growth (no : ¬R.Stop b K) (free : R.r B = B.card) (small : B.card ≤ h)
    (start : R.Thick B 1) (t : ℕ) (budget : h+2*t*K ≤ b) :
    ∃ T : Finset X, R.r T = T.card ∧ T.card ≤ h+2*t*K ∧ ∃ k, R.Thick T k ∧ 2^t ≤ k := by
  induction t with
  | zero => exact ⟨B,free,by simpa,1,start,by simp⟩
  | succ t ih =>
    rw [show 2*(t+1)*K = 2*t*K+2*K by ring] at budget ⊢
    obtain ⟨E,he,le,k,good,lo⟩ := ih (by omega)
    have := pow_pos (by decide : (0:ℕ) < 2) t
    obtain ⟨F,hf,lf,l,next,mid⟩ := improve no he (by omega) (by omega) good
    obtain ⟨T,ht,lt,m,last,high⟩ := improve no hf (by omega) (by omega) next
    exact ⟨T,ht,by omega,m,last,by rw [pow_succ]; omega⟩

variable [Fintype X]

theorem stabilize (W : R.LineWeight C d) (fresh : R.FreshPairs b d)
    (hc : 2 ≤ C) (space : b+2*(b+2) ≤ d)
    (free : R.r B = B.card) (small : B.card ≤ h) (start : R.Thick B 1)
    {t : ℕ} (lg : C ≤ 2^t) (budget : h+6*t*K ≤ b) : R.Stop b K := by
  by_contra no
  have cap : h+2*(3*t)*K ≤ b := by rwa [show 2*(3*t)*K = 6*t*K by ring]
  obtain ⟨T,ht,le,k,good,lo⟩ := double_growth no free small start (3*t) cap
  have high := W.line_bound fresh ht (by omega) good hc space
  have bound := Nat.pow_le_pow_left lg 3
  rw [← pow_mul,mul_comm t] at bound
  omega

theorem Anchor.narrow (A : R.Anchor b K) : (R.cut A.base).Narrow K A.l := by
  intro S size x y pair
  let m := ((R.cut A.base).interiors S x y).card
  obtain ⟨u,hu⟩ := fan_iff.mpr (show m ≤ ((R.cut A.base).interiors S x y).card from le_rfl)
  obtain ⟨T,inc,sub,base,full⟩ := R.independent_basis A.base S A.free
  have ct := (card_le_card sub).trans (card_union_le S A.base)
  exact A.ratio T inc base (by omega) m ⟨x,y,u,(cut_apart.mp pair).mono sub,
    (cut_fan.mp hu).same_span (R.spans_of_subset sub) full⟩

theorem Anchor.bound (A : R.Anchor b K) (W : R.LineWeight C d) (fresh : R.FreshPairs b d)
    (hc : 2 ≤ C) (space : b+2*(b+2) ≤ d) : A.l+2 < C^3 :=
  W.line_bound fresh A.free (by have := A.size; omega) A.good hc space

end QIso.Geometry.Rank
