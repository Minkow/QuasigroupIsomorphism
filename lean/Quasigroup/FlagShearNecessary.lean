import Quasigroup.TranslationSeries

/-! A reverse answer map alone would not justify branching on the last table. Prove that each true change preserves all forward colors, including the inactive rows. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FlagShear
open Shifts Short Schreier Shifts.Board
universe u v w z
variable {G : Type u} [Group G] {H N : Subgroup G} {e t : ℕ}

section
variable (b : Board G) [N.Normal] {A : Type u} [AddCommGroup A] [Finite A] [AddAction A b.X]
    {n : ℕ} [NeZero n] [Module (ZMod n) A] {K : Type} [Fintype K]
    {B : K → Type} [∀ k, AddCommGroup (B k)] [∀ k, Finite (B k)] [∀ k, DecidableEq (B k)]
    {d : Normalizer G A b.X} {φ : ∀ k, ZMod n →+ B k}

theorem passes (r : d.Represents N) (split : Split φ)
    (code : Code (ZMod n) (b.Colors → ℤ))
    (member : G → List G → Bool) (ok : ∀ g T, member g T = true ↔ g ∈ groupOf T)
    (T : List N) (gen : groupOf T = ⊤)
    (cap : ∑ k, Nat.card (B k) ≤ e) {g : G} (m : b.Match g) :
    (b.pass r split code member ok T gen cap).next.Match g := by
  letI := Fintype.ofFinite ((d.rows (ZMod n)).Points φ)
  letI : Fintype b.Colors := Fintype.ofList b.allColors b.listed
  let P := d.rows (ZMod n)
  let l := pattern A code b.left
  let z := pattern A code b.right
  have q := (d.encode code b.left b.right g).mpr ((b.pair g).mpr m)
  have w := (d.marked φ code b.left b.right g).mpr (q.coarse φ)
  exact (Board.equal (P.bits φ l) (P.bits φ z) g).mpr fun i =>
    (P.paint_bits φ l z i (g • i)).mpr (w i)
end

variable [Finite G] (test : G → List G → Bool)
    (valid : ∀ g L, test g L = true ↔ g ∈ groupOf L)

theorem eliminate (a : LayerData H N e) (b : Board G) (k : b.Fixed H) {g : G} (m : b.Match g) :
    (a.eliminate test valid b k).next.Match g := by
  letI := a.den
  letI := a.num
  letI := a.orders
  letI : ∀ i, NeZero (a.m i) := fun i => ⟨(a.positive i).ne'⟩
  letI := a.abelian.comm
  letI := a.abelian.module
  letI := NormalSection.translate H N (X := b.X) k
  exact passes b (a.abelian.represents (X := b.X) k) (CRT.system a.m a.coprime)
    (b.code _) test valid a.elements a.gen a.price m

theorem forward (p : Series e H N t) (b : Board G) (k : b.Fixed H) {g : G} (m : b.Match g) :
    (p.route test valid b k).last.Match g := by
  induction p generalizing b with
  | stop => exact m
  | step a p ih =>
    let w := a.eliminate test valid b k
    exact ih w.next w.fixed (eliminate test valid a b k m)

end QIso.FlagShear

