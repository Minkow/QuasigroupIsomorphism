import Quasigroup.FibreReadJoint

/-! If an element is invisible on the current base it also fixes the original base. Its retained action is then determined by the original shifts on the source row. The choice of a preimage here is used only in the cardinality proof. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FibreRead
open Equiv Short Schreier Glue Glue.Family Outline BatchWalk Sweep
universe u
variable {α β δ O G : Type u} [Fintype α] [Group O] [Group G]
    {P : Table α} {V : Family P} {a n k c : ℕ} {ε : ℝ}
    {b : V.Names → ℝ} {D : Call V a b O}
set_option maxHeartbeats 3800000
set_option synthInstance.maxSize 19000
set_option synthInstance.maxHeartbeats 350000
open Active FibreArchive
variable {Q : Table β} {w : Follow.Ink δ} {i : α → δ} {j : β → δ} {e : α ≃ β}
    (U : Origin D Q w i j e n k) {R : Rows D G} {J : V.Strip a}
namespace Slice
variable (s : Slice R J)

open Finset

theorem shifts (y : (s.project U).ker) :
    ∃ t, ∀ x : ↥(V.row J.val), (s.action U y.val x).val = U.W.perm (D.D.shift t) x.val := by
  obtain ⟨x,h⟩ := (s.pair U).rangeRestrict_surjective y.val
  change s.into U x = y.val at h
  have g : R.B.proj x.val = 1 := (s.right U x).symm.trans
    ((congrArg (s.project U) h).trans (MonoidHom.mem_ker.mp y.property))
  have p : D.proj (s.lift x) = 1 := by
    apply U.inj
    change D.σ (D.proj (R.B.incl x.val)) = D.σ 1
    rw [←R.base,g,map_one,map_one]
  obtain ⟨t,u⟩ := (D.D.fiber _).mp p
  exact ⟨t,fun z => by rw [u,←h]; exact s.value U x z⟩

theorem counts : Nat.card (s.project U).ker ≤ Nat.card (Tuple D.K J.val) := by
  choose t h using s.shifts U
  apply Nat.card_le_card_of_injective (fun y => Active.read D.K J.val (t y))
  intro x y e
  apply Subtype.ext
  apply Subtype.ext
  refine Prod.ext ((show s.project U x.val = 1 from x.property).trans
    (show s.project U y.val = 1 from y.property).symm) ?_
  change s.action U x.val = s.action U y.val
  apply Equiv.ext
  intro z
  apply Subtype.ext
  rw [h x,h y]
  exact U.W.same_row e z.property

theorem kernel (big : 2 ≤ n) : Nat.card (s.project U).ker ≤ n^(k*a) := by
  refine (s.counts U).trans ?_
  rw [Tuple,Nat.card_pi,pow_mul]
  have p := prod_le_prod' (s := univ) (fun i _ => U.small (i : ↥J.val).val)
  rw [prod_const,card_univ,Fintype.card_coe] at p
  exact p.trans (Nat.pow_le_pow_right (by positivity) J.property.2)

end Slice

end QIso.FibreRead

