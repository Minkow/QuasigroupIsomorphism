import Quasigroup.KernelScanWidth

/-! The reverse order gives the exact ascending normal series with abelian factors. This result also identifies the induced direct product on the quotient and bounds the storage for all retained lists. -/
set_option autoImplicit false
namespace QIso.KernelScan
open Short Subgroup Separation
universe u v w
variable {G : Type u} [Group G] {C W : Type u} [Group C] [Group W]
    {b t : ℕ} {Q : Finset ℕ}
set_option maxHeartbeats 720000
open QuotientScan NormalList
variable [Finite G] {Y : Type v} [MulAction G Y] [DecidableEq Y]
    (D : Data G) (U : List Y) (S : List G) (m n b : ℕ)
set_option synthInstance.maxHeartbeats 125000
set_option synthInstance.maxSize 8192
variable [Finite Y] (deg : Nat.card Y ≤ m) (image : Nat.card D.X ≤ n)
    (base : Sims.Base (⊤ : Subgroup G) U) (gen : groupOf S = ⊤)
    (room : Nat.card G < 2^(b+1)) (e : Endpoint D.view.rangeRestrict b t Q)
include deg image base gen room e

theorem realized :
    let R := compute D U S m n b
    let f := D.view.rangeRestrict
    Correct D b R ∧ R.rows.length ≤ t ∧ R.count ≤ (R.rows.length+2)*b ∧
    Nonempty (PrimeCuts.Series f b R.rows.length Q) ∧
      ∀ i, groupOf (term R.rows (R.rows.length-i)) = PrimeCuts.layer f b R.rows.length i := by
  let R := compute D U S m n b
  have h := computed D U S m n b deg image base gen room e
  have u : R.residual.length ≤ b := fast_length (Sims.decides deg base) room gen
  have r : Endpoint D.view.rangeRestrict b R.rows.length Q :=
    ⟨e.full,(h.series.done_iff _).mpr le_rfl,e.primes⟩
  exact ⟨h,(h.series.done_iff _).mp e.stops,h.bound u,⟨PrimeCuts.of_endpoint r⟩,
    fun i => h.series.groups _⟩

end QIso.KernelScan

