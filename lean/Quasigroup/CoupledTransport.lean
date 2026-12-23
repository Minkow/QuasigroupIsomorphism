import Quasigroup.CoupledSingle

/-! Terminal reduction of the arbitrary-position problem to full
color transport for subgroups of the second factor. -/
set_option autoImplicit false
namespace QIso.Coupled
open Short Schreier Glue
universe u v w z r t
variable {G : Type u} [Group G] {F : Type v} [Group F] {C : Type w} [Group C]
  {Y : Type z} [MulAction G Y] [MulAction F Y] [MulAction C Y]
  {A : Type r}

namespace Data
variable (d : Data G F C Y) (m : Methods G C Y A)

variable [Fintype Y] [DecidableEq Y] {member : G → List G → Bool}
  {U : List Y} (all : ∀ y, y ∈ U) (valid : Valid m d.right)
  (ok : ∀ g S, member g S = true ↔ g ∈ groupOf S)
  (r : G) (S : List G) (c e : Y → A)

def run (member : G → List G → Bool) (U : List Y) :=
  Soluble.execute (d.atom m c e) member r S (d.names U)

include all valid ok

theorem correct :
    (reply (d.run m r S c e member U).state).Correct
      (fun g => g ∈ coset r (groupOf S) ∧ ∀ y, c y = e (g • y)) := by
  have t := Soluble.correct (d.atom m c e) ok (d.local_task c e) (d.single m c e valid) r
    (Soluble.invariant (d.stable all S))
  exact fun g => (and_congr_right (fun _ => (d.total c e all g).symm)).trans (t g)

open Factors

theorem work [IsSolvable F] {a : ℝ} {β : ℕ}
    (order : PrimitivePrice.{z}) (linear : PrimitiveLinear.{z} a)
    (power : linearConstant a + 1 ≤ β) :
    let o := d.run m r S c e member U
    o.nodes ≤ U.toFinset.card^(β+2) ∧ o.leaves ≤ U.toFinset.card^(β+1) := by
  have t := Soluble.solve (d.atom m c e) ok (d.local_task c e) (d.single m c e valid)
    order linear power r (Soluble.invariant (d.stable all S)) (d.soluble S)
  exact ⟨t.2.1.trans (Nat.pow_le_pow_left (d.label_count U) _),
    t.2.2.trans (Nat.pow_le_pow_left (d.label_count U) _)⟩

omit all valid in
theorem compress [Finite G] (U : List Y) {t : G} {T : List G}
    (yes : (d.run m r S c e member U).state = some (t,T)) : 2^T.length ≤ Nat.card G :=
  Soluble.compressed (d.atom m c e) ok (u := r) (S := S) (U := d.names U) yes

end Data
end QIso.Coupled
