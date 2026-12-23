import Quasigroup.AxisScaleSeed
import Quasigroup.AxisScaleCover

/-! Apply the two restrictions to the subcover built from the actual generators. Record the true first index separately from the uniform inner allowance. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.AxisScale
open Clifford PrimeCuts
universe u
variable {d z n c k : ℕ} {ε : ℝ}
set_option maxHeartbeats 5600000
set_option synthInstance.maxSize 24700
set_option synthInstance.maxHeartbeats 465000

open Carry Factors KnownBoard FibreScale
variable (w : FibreScale.Ready n c ε) (top : k ≤ tableZ n ε^6)
    {G O : Type u} [Group G] [Group O] [Finite G] [Finite O] {l : List Axis.{u}}
    (p : WideBoard.Model O l n c ε) (π : G →* O)
    (q : Bound π n k 0)

open Short FibreAction
variable (law : KnownBoard.Laws.{u} c) (A : Board G) (based : A.Based)
    (S : List G) (gen : groupOf S = ⊤)

variable (deg : A.degree ≤ enlarge n ε)
    {X : Type u} [Finite X] {a : ℕ} [Fact a.Prime] (σ : G →* Equiv.Perm X)
    (bound : Nat.card X ≤ enlarge n ε) (hp : a ≤ enlarge n ε)

def span (n : ℕ) (ε : ℝ) := tableZ n ε * height n ε

def unitCost (n : ℕ) (ε : ℝ) := 2^(22*span n ε)

def limit (n i : ℕ) (ε : ℝ) :=
  i*(2^(2*2*costLog n^2/tableZ n ε)*2^(112*span n ε))

def board :
    let u := (seed w top p π q law A based S gen).joint
    Paid (σ.comp u.cover.point) a (costLog n) (tableZ n ε^8*costLog n^2)
      (losses (tableZ n ε)) (limit n (subgroup u.cover law).index ε) (unitCost n ε) := by
  letI := A.action
  let u := (seed w top p π q law A based S gen).joint
  have cap : Nat.card (Domain A.X l) ≤ 2^height n ε :=
    (base_size (by have := w.lifted.core.big; omega : 0 < enlarge n ε) deg
      (model w top p π (q.paid (by decide))).room).trans (whole w)
  have low : height n ε ≤ span n ε := Nat.le_mul_of_pos_left _ (window w).positive
  have above := (single w).trans (Nat.pow_le_pow_right (by decide) low)
  exact onCover u.cover (parameters w) (wide (window w)) (window w) law
    (tuples w.core.big p.room) (seed_size w top p π q law A based S gen)
    A.labels.entries (A.base based) cap (tall w) (high w) σ (bound.trans above)
    (hp.trans above) (le_trans (by omega) ((tall w).trans low)) ((high w).trans_le low) le_rfl
    w.core.setup.localRoom u.keys u.generate

end QIso.AxisScale

