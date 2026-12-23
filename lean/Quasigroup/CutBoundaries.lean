import Quasigroup.CutPerfect

/-! The cutoff applies to the order of the simple quotient. A small quasisimple block goes through its center. A large one admits no proper first step. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Cut
open Subgroup Factors Separation Moving
universe u v w z
variable {G : Type u} [Group G] {W : Type v} [Group W] {f : G →* W}
  {H U V : Subgroup G} {m n : ℕ}

def Terminal (m : ℕ) (H : Subgroup G) :=
  ∀ U : Subgroup G, U ≤ H → NormalBelow H U → (⁅H,H⁆ ≤ U ∨ U.relIndex H ≤ m) → H ≤ U

theorem Terminal.kept (e : Peel m H U) (t : Terminal m H) : U = H := by
  induction e with
  | link le a b => exact le_antisymm le (t _ le a b)
  | join _ _ h k =>
    have d := h t
    rw [k (d.symm ▸ t),d]

theorem Peel.normal_step {K : Subgroup G} (hn : K.Normal) (z : K.index ≤ m) :
    Peel m ⊤ K :=
  .link le_top (fun x _ y h => hn.conj_mem _ h x)
    (Or.inr (by rwa [relIndex_top_right]))

theorem Peel.tiny (e : Nat.card H ≤ m) : Peel m H ⊥ := by
  refine .link bot_le ?_ (Or.inr (by rwa [relIndex_bot_left]))
  intro x _ y hy
  rw [mem_bot] at hy
  simp [hy]

theorem Peel.small_center (c : (center G).index ≤ m) : Peel m (⊤ : Subgroup G) ⊥ := by
  refine (normal_step inferInstance c).join (.link bot_le ?_ (.inl ?_))
  · intro x _ y hy
    rw [mem_bot] at hy
    simp [hy]
  exact commutator_le.mpr (fun x _ y hy => mem_bot.mpr
    (commutatorElement_eq_one_iff_mul_comm.mpr (mem_center_iff.mp hy x)))

variable [Finite G]

theorem quasi_top (q : Quasi G) (e : m < (center G).index) :
    Terminal m (⊤ : Subgroup G) := by
  intro U _ t a
  rcases a with a|a
  · rwa [q.perfect] at a
  by_contra h
  have z : U ≤ center G := by
    intro x hx
    by_contra k
    exact h (q.part U (fun g => t g (mem_top g)) hx k).ge
  apply e.not_ge
  rw [←relIndex_top_right]
  exact (relIndex_le_of_le_left z (index_ne _ _)).trans a

theorem quasi_block (q : Quasi H) (e : m < (center H).index) :
    residual m H = H := by
  rw [←map_subtype,(quasi_top q e).kept (attained m ⊤),←MonoidHom.range_eq_map,range_subtype]

theorem small_block (e : (center H).index ≤ m) : Peel m H ⊥ := by
  have h := (Peel.small_center e).image H.subtype
  rwa [←MonoidHom.range_eq_map,range_subtype,Subgroup.map_bot] at h

end QIso.Cut

