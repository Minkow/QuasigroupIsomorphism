import Quasigroup.VectorChainCertify
import Quasigroup.VectorChainModes
import Quasigroup.VectorChainFrame

/-! Construct a single step from its actual generator list. The executable fallback uses the supplied index bound. The size estimate depends on the sum of the primary orders. -/
set_option autoImplicit false
namespace QIso.VectorChain
open Short Shifts FlagScan Separation VectorModel
universe u
variable {G : Type u} [Group G] {H N : Subgroup G} {S : List G}
    {P : Finset ℕ} {d : ℕ} (cap : Cap P d)
set_option maxHeartbeats 880000
set_option synthInstance.maxHeartbeats 140000
open Glue Schreier NormalSection
variable [Finite G] [H.Normal] [N.Normal] {m : ℕ}
    {member : G → List G → Bool} (ok : ∀ g S, member g S = true ↔ g ∈ groupOf S)
    (A : Stage G) (q : ℕ) (a : Abelian H N (LayerModuli.period P d q)) (gen : groupOf S = N)
    (fix : A.board.Fixed H) (small : Small ⊤ N m)
set_option synthInstance.maxSize 8192

def one : Frame A N (P.card*d) 1 := by
  letI := A.order.dec
  letI := units cap q
  letI := order cap q
  letI : (groupOf S).Normal := gen.symm ▸ (inferInstance : N.Normal)
  let c : Certified (∏ i, LayerModuli.parts P d q i) A.order S := certify A.order a gen fix
  let φ := VectorModel.project (LayerModuli.parts P d q)
  let O := primes (LayerModuli.active P d q)
  let U := decks cap q
  let f := A.board.source
  let h := A.board.target
  let W := run c φ O U f h
  have span : Small ⊤ (groupOf S) m := by rw [gen]; exact small
  have split := VectorModel.split (LayerModuli.coprime cap q)
  have read := sound (n := ∏ i, LayerModuli.parts P d q i) A.order a gen fix c f h
  let p : Board.Pass A.board N (P.card*d) := {
    next := W.board
    fixed := by rw [←gen]; exact fixed c φ O U f h
    size := (width c φ O U f h).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_left _ (price cap q)) _)
    need := Solver c φ f h
    slow := reference c φ f h split ok span
    restore q s :=
      let t := restore c φ O U f h split ok q s
      ⟨t.val,fun g => (read g).symm.trans (t.property g)⟩
  }
  exact Frame.link p W.order (VectorModel.compare c φ O U f h)
    (compare_eq c φ O U f h) (fun g t =>
      (run_iff c φ O U f h g).mpr (((read g).mpr t).coarse φ))

end QIso.VectorChain

