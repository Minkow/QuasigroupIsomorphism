import Quasigroup.FinitePalette
import Quasigroup.PaintBits
import Quasigroup.TranslationReturn

/-! One reduction on a pair of colorings, with the remaining
equations exposed as a solver parameter. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Shifts
open Short Schreier Glue
universe u v w s
variable {G : Type u} [Group G]

namespace Board
variable {H N : Subgroup G} {b : Board G} {e : ℕ}

structure Pass (b : Board G) (N : Subgroup G) (e : ℕ) where
  next : Board G
  fixed : next.Fixed N
  size : next.degree ≤ b.degree + b.degree ^ 8 * e
  need : Type u
  slow : need
  restore : need → next.Answer → b.Answer

variable (b) [N.Normal] {A : Type u} [AddCommGroup A] [Finite A] [AddAction A b.X]
    {n : ℕ} [NeZero n] [Module (ZMod n) A] {K : Type} [Fintype K]
    {B : K → Type} [∀ k, AddCommGroup (B k)] [∀ k, Finite (B k)] [∀ k, DecidableEq (B k)]
    {d : Normalizer G A b.X} {φ : ∀ k, ZMod n →+ B k}

def pass (r : d.Represents N) (split : Split φ)
    (code : Code (ZMod n) (b.Colors → ℤ))
    (member : G → List G → Bool) (ok : ∀ g T, member g T = true ↔ g ∈ groupOf T)
    (T : List N) (gen : groupOf T = ⊤)
    (cap : ∑ k, Nat.card (B k) ≤ e) : Pass b N e := by
  letI := Fintype.ofFinite ((d.rows (ZMod n)).Points φ)
  letI : Fintype b.Colors := Fintype.ofList b.allColors b.listed
  let P := d.rows (ZMod n)
  let l := pattern A code b.left
  let r' := pattern A code b.right
  let f := P.bits φ l
  let h := P.bits φ r'
  refine ⟨number f h G,r.removed φ,?_,d.Remaining φ code b.left b.right,
    Normalizer.reference code member ok _ _,fun t s => ?_⟩
  · exact (d.count φ).trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ cap) _)
  let q := Normalizer.lift r split code member ok T gen b.left b.right t s.val
    (fun g => (forall_congr' (fun i => (P.paint_bits φ l r' i (g • i)).symm)).trans
      ((equal f h g).symm.trans (s.property g)))
  exact ⟨q.val,fun g => (b.pair g).symm.trans (q.property g)⟩

end Board
end QIso.Shifts
