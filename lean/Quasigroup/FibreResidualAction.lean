import Quasigroup.FibreResidualProbe
import Quasigroup.AdicDigit

/-! Descent acts already on the row space. The permuted letters are covariant and the functions on them are pulled back. All three operations are independent of the chosen lift. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FibreResidual
open Glue Glue.Active Gluing Equiv Short Schreier Finset Module
universe u
variable {I J H G : Type u} [Group H] [Group G] {π : H →* G}
    {p : ℕ} [Fact p.Prime] {E : I → Type u} [∀ i, AddCommGroup (E i)]
    [∀ i, Module (ZMod p) (E i)] {N : Kernel E π} {strip : J → Finset I}
    {L : Rows (ZMod p) E strip} (U : Laws N L) (S : Slots N p)
set_option maxHeartbeats 3300000
set_option synthInstance.maxSize 19000
set_option synthInstance.maxHeartbeats 350000

open Laws

variable [DecidableEq I] [DecidableEq J] (d : ℕ)

def rows : U.answer S d →* End (ZMod p) (Space L.D) where
  toFun b := U.onD (U.choose S d b)
  map_one' := (U.descends ((U.chosen S d 1).trans (map_one π).symm)).trans U.on_id
  map_mul' b c := by
    have e : π (U.choose S d (b*c)) = π (U.choose S d b * U.choose S d c) := by
      rw [map_mul,U.chosen,U.chosen,U.chosen]; rfl
    exact (U.descends e).trans (U.on_mul _ _)

theorem rows_at (g : U.answer S d) {x : H} (hx : π x = g.val) :
    rows U S d g = U.onD x := U.descends ((U.chosen S d g).trans hx.symm)

def read (g : U.answer S d) (q : Probe L) : Probe L := by
  refine ⟨(rows U S d g).dualMap q.val,?_⟩
  obtain ⟨R,e,h⟩ := q.property
  exact ⟨R.image (U.back (U.choose S d g)),card_image_le.trans e,
    h.transport (U.motion S (U.choose S d g)).second⟩

theorem read_one (q : Probe L) : read U S d 1 q = q := by
  apply Subtype.ext
  change (rows U S d 1).dualMap q.val = q.val
  rw [map_one]
  rfl

theorem read_mul (b c : U.answer S d) (q : Probe L) :
    read U S d (b*c) q = read U S d c (read U S d b q) := by
  apply Subtype.ext
  change (rows U S d (b*c)).dualMap q.val = _
  rw [map_mul]
  rfl

def perm : U.answer S d →* Perm (Probe L) where
  toFun b := {
    toFun := read U S d b⁻¹
    invFun := read U S d b
    left_inv q := by rw [←read_mul,inv_mul_cancel,read_one]
    right_inv q := by rw [←read_mul,mul_inv_cancel,read_one] }
  map_one' := Perm.ext fun q => by
    change read U S d 1⁻¹ q = q
    rw [inv_one,read_one]
  map_mul' b c := Perm.ext fun q => by
    change read U S d (b*c)⁻¹ q = _
    rw [mul_inv_rev,read_mul]
    rfl

theorem pack_move (g : U.answer S d) (x : Space L.D) :
    letI := Adic.perm (perm U S d) (ZMod p)
    pack (rows U S d g x) = g • pack x := by
  letI := Adic.perm (perm U S d) (ZMod p)
  funext q
  change _ = pack x (read U S d g⁻¹⁻¹ q)
  rw [inv_inv]
  rfl

end QIso.FibreResidual

