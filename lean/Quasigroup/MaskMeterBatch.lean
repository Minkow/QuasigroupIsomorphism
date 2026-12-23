import Quasigroup.MaskMeterMeasure
import Quasigroup.MaskMeterWalk

/-! Each left representative gives one masked color call. Compute the kernel, projection and lifting table only once for the whole list. -/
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

def batch (u : G) (S : List G) (x : d.Label) : State G × ℕ :=
  let R := d.reps x S
  let T := raw (d.test x) S R
  let L := m.sectionAt T
  let V := T.map d.right
  let a := d.mask x c
  let answers := R.map fun g =>
    let r := u*g
    let w := q.apply V a (d.mask x (fun y => e (r • y)))
    (Records.shift r (L.pull w.1),w.2)
  (Records.join (answers.map Prod.fst),(answers.map Prod.snd).sum)

theorem same (u : G) (S : List G) (x : d.Label) :
    (batch d m q c e u S x).1 = d.atom m c e u S x := by
  simp only [batch,Data.atom,Data.branch,Data.ker,List.map_map,Function.comp_def,q.eq]

theorem per_leaf (u : G) (S : List G) (x : d.Label) :
    (batch d m q c e u S x).2 ≤ (d.reps x S).length*k := by
  simp only [batch,List.map_map,Function.comp_def]
  exact sum_list _ _ k (fun _ => q.price _ _ _)

theorem fee (u : G) (S : List G) (x : d.Label) :
    (batch d m q c e u S x).2 ≤ (Fintype.card Y + 1)*k :=
  (per_leaf d m q c e u S x).trans (Nat.mul_le_mul_right _ (fuel_cap d S x))

theorem exact_count (u : G) (S : List G) (x : d.Label) :
    (batch d m (unit m) c e u S x).2 = (d.reps x S).length := by
  simp only [batch,List.map_map,Function.comp_def,unit]
  generalize d.reps x S = L
  induction L <;> simp_all [Nat.add_comm]

end QIso.MaskMeter

