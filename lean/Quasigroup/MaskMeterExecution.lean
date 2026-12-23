import Quasigroup.MaskMeterBatch

/-! Unit price now counts right-factor searches, including every unsuccessful mask and excluding all leaves skipped after rejection. -/
set_option autoImplicit false
namespace QIso.MaskMeter
open Short Schreier Glue Soluble
universe u v w z r
variable {G : Type u} {X : Type v} {k : ℕ}
set_option maxHeartbeats 480000

open Coupled
variable {F : Type w} {C : Type z} {Y : Type v} {A : Type r}
    [Group G] [Group F] [Group C]
    [MulAction G Y] [MulAction F Y] [MulAction C Y]
    [Fintype Y] [DecidableEq Y]
    (d : Data G F C Y) (m : Methods G C Y A)

variable (q : Measure m k) (c e : Y → A)

variable (member : G → List G → Bool) (u : G) (S : List G) (U : List Y)

def measured := run (batch d m q c e) member u S (d.names U)

theorem charged :
    Same ((Fintype.card Y+1)*k)
      (measured d m q c e member u S U) (d.run m u S c e member U) :=
  comparable _ _ (same d m q c e) (fee d m q c e) member u S (d.names U)

theorem calls :
    (measured d m (unit m) c e member u S U).leaves ≤
      (Fintype.card Y+1)*(d.run m u S c e member U).leaves := by
  simpa only [Nat.mul_one] using (charged d m (unit m) c e member u S U).cost

theorem result :
    (measured d m q c e member u S U).state = (d.run m u S c e member U).state :=
  (charged d m q c e member u S U).eq

end QIso.MaskMeter

