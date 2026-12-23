import Quasigroup.InnerLayerSpan
import Quasigroup.PerfectSlices

/-! Global derived length from only the commutators of each perfect subgroup with its own kernel. The central remainders are paid for by the first derived step, regardless of their orders. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Separation.InnerLayer
open Subgroup Extension
universe u v w
variable {G : Type u} [Group G] {W : Type u} [Group W] {H R S : Subgroup G}
    {p a b : ℕ} {π : G →* W}
set_option maxHeartbeats 550000


theorem intersection [H.Normal] [R.Normal] (pf : Perfect H) :
    ⁅H,R⁆ = ⁅H,H ⊓ R⁆ :=
  le_antisymm ((idempotent pf).symm.le.trans (commutator_mono le_rfl (commutator_le_inf _ _)))
    (commutator_mono le_rfl inf_le_right)

variable {ι : Type u} {P U : ι → Subgroup G} {c : ι → ℕ} {t : ℕ}

theorem join [S.Normal] (h : ∀ i, ⁅P i,R⁆ ≤ S) (s : Finset ι) : ⁅s.sup P,R⁆ ≤ S := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.sup_empty,commutator_bot_left]; exact bot_le
  | @insert i s m ih =>
    rw [Finset.sup_insert,join_iff]
    exact ⟨h i,ih⟩

abbrev pieces (P : ι → Subgroup G) (R : Subgroup G) (i : ι) :=
  ⁅P i,P i ⊓ R⁆

theorem controls [Fintype ι] [R.Normal] (h : ∀ i, (P i).Normal)
    (pf : ∀ i, Perfect (P i)) :
    ⁅Finset.univ.sup P,R⁆ ≤ Finset.univ.sup (pieces P R) := by
  haveI n : ∀ i, (pieces P R i).Normal := by
    intro i
    haveI := h i
    infer_instance
  haveI := join_normal n Finset.univ
  apply join
  intro i
  haveI := h i
  exact (intersection (pf i)).le.trans
    (Finset.le_sup (f := pieces P R) (Finset.mem_univ i))

theorem stops [Fintype ι] [R.Normal] (h : ∀ i, (P i).Normal)
    (pf : ∀ i, Perfect (P i)) (cl : ∀ i, ClassLE (pieces P R i) (c i))
    (cheap : ∑ i, c i < 2^t) : derived (Finset.univ.sup P ⊓ R) (t+1) = ⊥ := by
  haveI n : ∀ i, (pieces P R i).Normal := by
    intro i
    haveI := h i
    infer_instance
  haveI := join_normal n Finset.univ
  rw [shift]
  have k := (commutator_mono (inf_le_left (a := Finset.univ.sup P) (b := R))
    (inf_le_right (a := Finset.univ.sup P) (b := R))).trans (controls h pf)
  exact bot_unique ((derived_mono k t).trans_eq ((sum_classes n cl Finset.univ).ends cheap))

end QIso.Separation.InnerLayer

