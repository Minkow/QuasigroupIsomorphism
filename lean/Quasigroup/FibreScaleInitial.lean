import Quasigroup.FibreScaleBound

/-! Budget the old projection before and after restricting to its actual image. There is still room for one coordinate and three row entries. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FibreScale
open Short Schreier Glue Factors KnownBoard Clifford PrimeCuts FibreLink
universe u
variable {n c k : ℕ} {ε : ℝ}
set_option maxHeartbeats 3600000
set_option synthInstance.maxSize 19000
set_option synthInstance.maxHeartbeats 360000
open Carry Glue.Family FibreAction
variable {α O : Type u} [Fintype α] [Group O] {P : Table α} {V : Family P}
    {m : ℕ} {l : List Axis.{u}} (w : Ready n c ε)
    (top : k ≤ tableZ n ε ^ 6) (big : Fintype.card α ≤ n) (room : m ≤ costLog n)
    (C : Call V 3 (fun _ => (k:ℝ)*m) O)

include w big room in
theorem initial : Bound C.σ n k 0 := by
  have t := C.costs (c := (k:ℝ)) (l := costLog n)
    (fun _ => by gcongr) (big.trans (binary w.core.big)) (by positivity)
  constructor
  · simpa only [Nat.cast_zero,zero_mul,add_zero] using t.1
  simpa only [Nat.cast_zero,zero_mul,add_zero] using t.2

include w big room in
theorem image : Bound (C.σ.comp C.proj.range.subtype) n k 0 :=
  (initial w big room C).mono _ C.proj.range.subtype_injective

include w top in
theorem degree_plus : 2*maximum n k + n ≤ enlarge n ε := by
  let s := FibrePrice.scale n k
  have p : 2 ≤ s := (show 2 ≤ n+4 by omega).trans (FibrePrice.basics w.core.big k).2.1
  have h : n ≤ maximum n k := by unfold maximum; omega
  calc
    _ ≤ 3*s^5 := by have : maximum n k ≤ s^5 := FibreLedger.width w.core.big k; omega
    _ ≤ s^2*s^5 := Nat.mul_le_mul_right _ (by nlinarith)
    _ = s^7 := by ring
    _ ≤ s^100 := Nat.pow_le_pow_right (by omega) (by decide)
    _ ≤ _ := scale w top

end QIso.FibreScale

