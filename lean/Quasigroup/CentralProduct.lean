import Quasigroup.CentralWeight

/-! Quantitative product theorem for normal nilpotent subgroups.
They need not commute with one another. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Separation
open Subgroup
universe u v w
variable {G : Type u} [Group G] {H K L T : Subgroup G}

def follow (D L : Subgroup G) : ℕ → Subgroup G
  | 0 => L
  | t+1 => follow D ⁅L,D⁆ t

theorem follow_join (D H K : Subgroup G) [D.Normal] [H.Normal] [K.Normal] (t : ℕ) :
    follow D (H ⊔ K) t = follow D H t ⊔ follow D K t := by
  induction t generalizing H K with
  | zero => rfl
  | succ t ih => rw [follow,join_left,ih]; rfl

theorem follow_level (D : Subgroup G) (i t : ℕ) :
    follow D (level D (i+1)) t = level D (i+1+t) := by
  induction t generalizing i with
  | zero => rfl
  | succ t ih =>
    rw [follow,show i+1+(t+1) = (i+1)+1+t by omega]
    exact ih (i+1)

theorem mixed [H.Normal] [K.Normal] [L.Normal] {m n i j t : ℕ}
    (a : ClassLE H m) (b : ClassLE K n) (x : L ≤ level H i) (y : L ≤ level K j)
    (large : m+n < i+j+t) :
    follow (H ⊔ K) L t = ⊥ := by
  induction t generalizing L i j with
  | zero =>
    rw [follow]
    by_cases h : m < i
    · exact bot_unique (x.trans_eq (a.kills h))
    exact bot_unique (y.trans_eq (b.kills (by omega)))
  | succ t ih =>
    rw [follow,join_right,follow_join]
    have u := (commutator_mono x (le_refl H)).trans (extra H i)
    have v := (commutator_mono y (le_refl K)).trans (extra K j)
    rw [ih u ((commutator_le_left L H).trans y) (by omega),
      ih ((commutator_le_left L K).trans x) v (by omega),sup_bot_eq]

theorem ClassLE.join [H.Normal] [K.Normal] {m n : ℕ} (a : ClassLE H m) (b : ClassLE K n) :
    ClassLE (H ⊔ K) (m+n) := by
  unfold ClassLE
  rw [show m+n+1 = 0+1+(m+n) by omega,←follow_level]
  change follow (H ⊔ K) (H ⊔ K) _ = _
  rw [follow_join,mixed (L := H) (t := m+n) a b (i := 1) (j := 0) le_rfl le_top (by omega),
    mixed (L := K) (t := m+n) a b (i := 0) (j := 1) le_top le_rfl (by omega),sup_bot_eq]

theorem ClassLE.trivial : ClassLE (⊥ : Subgroup G) 0 := rfl

end QIso.Separation
