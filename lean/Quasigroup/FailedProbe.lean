import Quasigroup.Recipe

/-! Extract the failed test, charge only distinct parameters and
discard the root. Strictness before discarding is essential. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Geometry.Probe
open Finset Prefix Updates
universe u v
variable {X : Type u} {Y : Type v} [DecidableEq X] [DecidableEq Y]
    {A : Finset X} {B : Finset Y} {s k b C : ℕ}

variable [Fintype X] {z : X} {t : X → X → Finset X} {i : ℕ}

theorem reduce_gap {m a j r : ℕ} (hc : 0 < C) (size : j ≤ a)
    (bad : ¬Gap m C a r) : ¬Gap m C j r := by
  have e := Nat.pow_le_pow_right hc (Nat.succ_le_succ size)
  rintro (u|v)
  · exact bad (Or.inl (u.trans e))
  exact bad (Or.inr (v.trans (Nat.mul_le_mul_right _ e)))

theorem failed (hc : 0 < C) (fit : b+3 ≤ s)
    (bad : ¬(tests A k b C s).Pass C s z t i) :
    ∃ D : Recipe A b C, D.support.card ≤ s ∧
      ¬Gap A.card C D.support.card (D.read k s i z t).card := by
  by_contra! every
  apply bad
  refine ⟨?_,?_,?_⟩
  · intro S size
    have h := every (.output S) size
    rw [Recipe.read,Recipe.data,Updates.step] at h
    exact h
  · intro S size x
    have le := card_insert_le x S
    exact of_not_not (fun a => reduce_gap hc le a (every (.trace S x) (by exact le.trans size)))
  intro d p l
  let D : Recipe A b C := .terminal d
  change d.2.1.length = params d.1 at p
  change d.2.2.length < arityV d.1 at l
  have le : D.support.card ≤ params d.1 + d.2.2.length :=
    card_image_le.trans ((card_union_le _ _).trans
      (Nat.add_le_add (d.2.1.toFinset_card_le.trans_eq p) d.2.2.toFinset_card_le))
  have sz := le.trans ((Nat.add_le_add_left l.le _).trans ((arity _).trans fit))
  have r := every D sz
  dsimp only [D] at r
  rw [Recipe.read,card_image_of_injective _ Subtype.val_injective] at r
  exact of_not_not (fun a => reduce_gap hc le a r)

structure Failure (A : Finset X) (k b C s : ℕ) (z : X) (t : X → X → Finset X) where
  round : ℕ
  within : round < Fintype.card X^(s+2)
  D : Recipe A b C
  small : D.support.card ≤ s
  rejected : ¬Gap A.card C D.support.card (D.read k s round z t).card

theorem failure (hc : 0 < C) (fit : b+3 ≤ s)
    (bad : ¬Checks A k b C s z t (neutral A b C)) :
    Nonempty (Failure A k b C s z t) := by
  unfold Checks at bad
  push_neg at bad
  obtain ⟨i,hi,e⟩ := bad
  obtain ⟨D,a,q⟩ := failed hc fit e
  exact ⟨⟨i,hi,D,a,q⟩⟩

namespace Failure
variable (F : Failure A k b C s z t)
abbrev args := F.D.support
def smaller := (F.D.read k s F.round z t).erase z

theorem outside : z ∉ F.smaller := notMem_erase _ _

theorem drop : C^(F.args.card+1) ≤ F.smaller.card ∧
    C^(F.args.card+1)*F.smaller.card < A.card := by
  have h := F.rejected
  rw [Gap,not_or,not_le,not_le] at h
  refine ⟨?_,lt_of_le_of_lt (Nat.mul_le_mul_left _ card_erase_le) h.2⟩
  unfold smaller args
  rw [card_erase_eq_ite]
  split <;> omega

end Failure
end QIso.Geometry.Probe
