import Quasigroup.FlatLabels
import Quasigroup.CrossingCount

/-! The flat bound used to decode a record in (F12). No projective
coordinates are needed for flats of this size. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Geometry.Rank
open Finset
universe u
variable {X : Type u} [DecidableEq X] {R : Rank X} {B Z : Finset X} {x : X} {k j : ℕ}

theorem SmallLines.with_pivot (lines : R.SmallLines B k) (base : R.r B = B.card)
    (hx : x ∈ B) (span : R.Spans B Z) (pivot : ∀ z ∈ Z, ¬R.Has (B.erase x) z)
    (inj : Set.InjOn (R.direction ∅) ↑Z) : Z.card ≤ (k+1)^(B.card-1) := by
  rw [← card_erase_of_mem hx]
  apply label_count (B.erase x) (fun y => R.direction ((B.erase x).erase y))
  · intro a ha b hb ne
    have nz (z : X) (hz : z ∈ Z) : ¬ R.Has ∅ z :=
      fun e => pivot z hz (e.up (empty_subset _))
    have pair : R.Apart ∅ a b := ⟨nz a ha,fun e =>
      ne (inj ha hb (direction_iff.mpr (parallel_of_dep e (nz b hb)).symm.toLink))⟩
    obtain ⟨y,hy, apart⟩ := pivot_separates base hx pair (span a ha) (span b hb) (pivot a ha)
    exact ⟨y,hy,apart.distinct⟩
  exact fun _ hy => lines.read base hx hy span pivot

theorem SmallLines.basis_count (lines : R.SmallLines B k) (base : R.r B = B.card)
    (span : R.Spans B Z) (live : ∀ z ∈ Z, ¬R.Has ∅ z)
    (inj : Set.InjOn (R.direction ∅) ↑Z) : Z.card ≤ B.card*(k+1)^(B.card-1) := by
  let U (x : X) := Z.filter fun z => ¬ R.Has (B.erase x) z
  have cover : Z ⊆ B.biUnion U := by
    intro z hz
    obtain ⟨x,hx,pivot⟩ := pivot_exists base (live z hz) (span z hz)
    exact mem_biUnion.mpr ⟨x,hx,mem_filter.mpr ⟨hz,pivot⟩⟩
  refine (card_le_card cover).trans (card_biUnion_le_card_mul B U _ ?_)
  intro x hx
  have le : U x ⊆ Z := filter_subset _ _
  exact lines.with_pivot base hx (span.down le) (fun _ h => (mem_filter.mp h).2)
    (inj.mono (coe_subset.mpr le))

theorem SmallLines.flat (lines : R.SmallLines B k) (span : R.Spans B Z)
    (live : ∀ z ∈ Z, ¬R.Has ∅ z) (inj : Set.InjOn (R.direction ∅) ↑Z)
    (bound : R.r B ≤ j) : Z.card ≤ j*(k+1)^(j-1) := by
  obtain ⟨A,sub,base,full⟩ := Scene.supporting_basis R B
  have limit := (base.symm.le.trans (R.mono sub)).trans bound
  exact ((lines.restrict sub).basis_count base (full.trans span) live inj).trans
    (Nat.mul_le_mul limit (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.sub_le_sub_right limit 1)))

namespace Scene
variable [Fintype X] {h r n : ℕ} (D : R.Scene h r n) {Q : Finset X}

theorem small_lines (fit : 4*h+4 ≤ n) (size : Q.card ≤ 2*h+2) :
    D.joint.SmallLines (Q.image D.point) (2*D.l) := by
  intro S sQ a ha b hb pair Z inner inj
  obtain ⟨x,_,rfl⟩ := mem_image.mp ha
  obtain ⟨y,_,rfl⟩ := mem_image.mp hb
  let U := S.image (Code.pt)
  have small : U.card ≤ 2*h+1 := by
    have ct : (Q.image D.point).card ≤ Q.card := card_image_le
    have := card_lt_card sQ
    exact card_image_le.trans (by omega)
  have eq : U.image D.point = S := by
    rw [show U = _ from rfl,image_image]
    conv => rhs; rw [← image_id (s := S)]
    apply image_congr
    intro c hc
    obtain ⟨z,_,rfl⟩ := mem_image.mp (sQ.1 hc)
    rfl
  rw [← eq] at pair inner inj
  exact D.completed_line small fit ((D.original_pair (by omega)).mp pair) Z inner inj

theorem flat_count (fit : 4*h+4 ≤ n) (size : Q.card ≤ 2*h+2) (Z : Finset (R.Code h r))
    (span : D.joint.Spans (Q.image D.point) Z) (live : ∀ c ∈ Z, ¬D.joint.Has ∅ c)
    (inj : Set.InjOn (D.joint.direction ∅) ↑Z) (rank : R.r Q ≤ j) :
    Z.card ≤ j*(2*D.l+1)^(j-1) := by
  apply (D.small_lines fit size).flat span live inj
  rw [D.supply.original_rank (by omega)]
  exact rank

end Scene
end QIso.Geometry.Rank
