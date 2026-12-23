import Quasigroup.ClosedExtension

/-! A numerical bound on finite perfect central extensions suffices. If the original factor is not closed, any nontrivial perfect central extension of it is already closed when the bound is two. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.PrimeCuts
open Subgroup Separation Separation.Extension
universe u v w
variable {G : Type u} [Group G] {l a b c : ℕ}
set_option synthInstance.maxHeartbeats 125000
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 900000

variable {Y Z : Type u} [Group Y] [Group Z]

def AtMostTwo (Y : Type u) [Group Y] : Prop :=
  ∀ {P : Type u} [Group P] [Finite P] (z : P →* Y), Function.Surjective z →
    Perfect (⊤ : Subgroup P) → Central z.ker → Nat.card z.ker ≤ 2

structure Double (Y : Type u) [Group Y] where
  L : Type u
  [group : Group L]
  [finite : Finite L]
  z : L →* Y
  onto : Function.Surjective z
  central : Central z.ker
  tiny : Nat.card z.ker ≤ 2
  perfect : Perfect (⊤ : Subgroup L)
  closed : Closed L

attribute [instance] Double.group Double.finite

theorem product_order (f : G →* Y) (u : Function.Surjective f) :
    Nat.card G = Nat.card f.ker * Nat.card Y := by
  rw [← f.ker.card_mul_index,index_ker]
  exact congrArg (Nat.card f.ker * ·) (Nat.card_congr
    (MulEquiv.subgroupCongr (MonoidHom.range_eq_top.mpr u) |>.trans Subgroup.topEquiv).toEquiv)

theorem ker_order [Finite Z] (f : G →* Y) (z : Y →* Z)
    (s : Function.Surjective f) (t : Function.Surjective z) :
    Nat.card (z.comp f).ker = Nat.card f.ker * Nat.card z.ker := by
  apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := Z))
  rw [←product_order (z.comp f) (t.comp s),product_order f s,product_order z t,mul_assoc]

theorem capped [Finite Y] [Finite Z] (m : AtMostTwo Z) (z : Y →* Z)
    (s : Function.Surjective z) (t : Central z.ker) (k : z.ker ≠ ⊥) :
    Closed Y := by
  intro P _ _ f u v c
  by_contra bad
  have h := m (z.comp f) (s.comp u) v (composite v c t)
  rw [ker_order _ _ u s] at h
  have a : 2 ≤ Nat.card f.ker := (one_lt_card_iff_ne_bot _).mpr bad
  have b : 2 ≤ Nat.card z.ker := (one_lt_card_iff_ne_bot _).mpr k
  exact (by decide : ¬2*2 ≤ 2) ((Nat.mul_le_mul a b).trans h)

theorem of_two [Finite Y] (p : Perfect (⊤ : Subgroup Y)) (m : AtMostTwo Y) :
    Nonempty (Double Y) := by
  by_cases c : Closed Y
  · refine ⟨⟨Y,MonoidHom.id _,Function.surjective_id,?_,?_,p,c⟩⟩
    · rw [MonoidHom.ker_id]; exact central_iff.mpr bot_le
    rw [MonoidHom.ker_id,card_bot]
    decide
  unfold Closed at c
  push Not at c
  obtain ⟨P,i,j,f,u,v,h,t⟩ := c
  exact ⟨⟨P,f,u,h,m f u v h,v,capped m f u h t⟩⟩

end QIso.PrimeCuts

