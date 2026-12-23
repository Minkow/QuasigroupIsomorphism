import Quasigroup.ShearBillRecover

/-! Read the coarse coset from the two actual numbered images before replaying the correction on their common domain. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.ShearBill
open DigitTrace LiftMeter Shifts Short Glue Schreier
universe u v w z
variable {G : Type u} [Group G] {n m : ℕ} {l : Prices}
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 14500

variable [Finite G] {N : Subgroup G} (b : Board G) [N.Normal]
    {A : Type u} [AddCommGroup A] [Finite A] [AddAction A b.X]
    [NeZero n] [Module (ZMod n) A] {K : Type} [Fintype K]
    {B : K → Type} [∀ k, AddCommGroup (B k)] [∀ k, Finite (B k)] [∀ k, DecidableEq (B k)]
    {d : Normalizer G A b.X} {φ : ∀ k, ZMod n →+ B k} {e : ℕ}
    (r : d.Represents N) (split : Split φ) (code : Code (ZMod n) (b.Colors → ℤ))
    {member : G → List G → Bool} (ok : ∀ g T, member g T = true ↔ g ∈ groupOf T)
    {T : List N} (gen : groupOf T = ⊤) (cap : ∑ k, Nat.card (B k) ≤ e)

def pass (M : Meter (d.rows (ZMod n)) φ (pattern A code b.left) (pattern A code b.right) m)
    (read : MeterLog M l) (s : (b.pass r split code member ok T gen cap).next.Answer) :
    Trace s.val ((b.pass r split code member ok T gen cap).restore M.erase s).val m l := by
  letI := Fintype.ofFinite ((d.rows (ZMod n)).Points φ)
  letI : Fintype b.Colors := Fintype.ofList b.allColors b.listed
  let P := d.rows (ZMod n)
  let left := pattern A code b.left
  let right := pattern A code b.right
  let f := P.bits φ left
  let h := P.bits φ right
  have valid : (reply s.val).Correct (P.Coarse φ left right) :=
    fun g => (d.marked φ code b.left b.right g).symm.trans
      ((forall_congr' (fun i => (P.paint_bits φ left right i (g • i)).symm)).trans
        ((Board.equal f h g).symm.trans (s.property g)))
  have bound : Nat.card (ZMod n) ≤ n := by rw [Nat.card_eq_fintype_card,ZMod.card]
  exact recover (r.layer (ZMod n)) ok split gen (Normalizer.listed code b.left)
    bound M (@read) s.val valid

end QIso.ShearBill

