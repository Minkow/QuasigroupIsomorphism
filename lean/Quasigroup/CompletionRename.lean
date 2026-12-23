import Quasigroup.RowRename
import Quasigroup.PairRename

/-! Construct the target completion with the transported component
and contraction. No separate choice of a target component is used. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Geometry.Correspondence
open Finset Probe Rank FSize
universe u v w
variable {α : Type u} {β : Type v} {Ω Γ : Type w}
    [Fintype α] [Fintype β] [DecidableEq Ω] [DecidableEq Γ] [Fintype Ω] [Fintype Γ]
    {P : Table α} {Q : Table β} {C M s k h : ℕ}
    {A : Finset Ω} {B : Finset Γ} {G : OrbitData P Ω C M} {J : OrbitData Q Γ C M}
    (f : Correspondence G J A B)

variable (U : Completion G A s k h) {E : Stable B s} (r : f.w.Related U.D.F E.F)
    (settled : E.F = finalRows B k (b h C) C s J.root J.third (neutral B (b h C) C))

abbrev component (r : f.w.Related U.D.F E.F) := (Marked.ambient r).partRank (2*k) U.start
abbrev contract (r : f.w.Related U.D.F E.F) := (f.component U r).cut U.B
abbrev targetScene (r : f.w.Related U.D.F E.F) := (f.contract U r).scene U.F

theorem subtable (S : Finset (↥(U.D.ambient.part (2*k) U.start))) :
    (U.H.generated (U.D.inject k U.start) S).image f.e =
      (f.targetRows U r).generated (E.inject k (f.w.sub U.start))
        (S.image (f.contract U r).e) :=
  f.generation U.H (f.targetRows U r) (f.contract U r).e _ _
    (fun _ => rfl) U.same_index U.same_root rfl rfl S

def completion (r : f.w.Related U.D.F E.F)
    (settled : E.F = finalRows B k (b h C) C s J.root J.third (neutral B (b h C) C)) :
    Completion J B s k h where
  D := E
  other := neutral B (b h C) C
  computed := settled
  H := f.targetRows U r
  same_index := rfl
  same_root := rfl
  start := f.w.sub U.start
  B := U.B.image (f.component U r).e
  free := ((f.component U r).rank U.B).symm.trans
    (U.free.trans (card_image_of_injective _ (f.component U r).e.injective).symm)
  budget := (Nat.add_le_add_right card_image_le _).trans U.budget
  F := f.targetScene U r
  line := U.line
  live := by
    let q := f.contract U r
    have e := congrArg Finset.card q.active_eq
    rw [card_image_of_injective _ q.e.injective] at e
    exact f.w.card.symm.le.trans (U.live.trans_eq (congrArg (2*C^2 * ·) e))
  cap z := by
    let q := f.contract U r
    obtain ⟨d,rfl⟩ := (q.jointMap U.F (f.targetScene U r)).sets.surjective z
    rw [← q.fibres U.F (f.targetScene U r) d]
    exact card_image_le.trans (U.cap d)
  generated z := by
    let q := f.contract U r
    obtain ⟨d,rfl⟩ := (q.jointMap U.F (f.targetScene U r)).sets.surjective z
    rw [← q.fibres U.F (f.targetScene U r) d,← f.subtable U r]
    exact card_image_le.trans (U.generated d)
  pairs := by
    rw [← (f.contract U r).pairs U.F (f.targetScene U r),← f.w.card]
    exact card_image_le.trans U.pairs

end QIso.Geometry.Correspondence
