import Quasigroup.LiftMeterReturn
import Quasigroup.LiftMeterJoin
import Quasigroup.VectorModelMeasured
import Quasigroup.VectorChainOne

/-! Run the measured digit solver at the very layer produced by the executable forward reduction. The bound uses the clipped prime powers of this layer. -/
set_option autoImplicit false
namespace QIso.LiftMeter
open VectorChain
open Short Shifts FlagScan Separation VectorModel
universe u
variable {G : Type u} [Group G] {H N : Subgroup G} {S : List G}
    {P : Finset ℕ} {d : ℕ} (cap : Cap P d)
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 140000
open Glue Schreier NormalSection
variable [Finite G] [H.Normal] [N.Normal] {m : ℕ}
    {member : G → List G → Bool} (ok : ∀ g S, member g S = true ↔ g ∈ groupOf S)
    (A : Stage G) (q : ℕ) (a : Abelian H N (LayerModuli.period P d q)) (gen : groupOf S = N)
    (fix : A.board.Fixed H) (small : Small ⊤ N m)
set_option synthInstance.maxSize 8192


noncomputable def forLayer {z M : ℕ} (pol : Adic.Policy G z d M)
    (room : Nat.card G ≤ 2^z) (limit : A.board.degree ≤ M) :
    Plan (one cap ok A q a gen fix small) (LayerModuli.bill P d q) := by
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
  have split := VectorModel.split (LayerModuli.coprime cap q)
  have read := sound (n := ∏ i, LayerModuli.parts P d q i) A.order a gen fix c f h
  let meter := measured c f h ok pol (LayerModuli.coprime cap q) room limit (digits cap q)
  have good (s : (VectorModel.run c φ O U f h).board.Answer) := fun g =>
    (run_iff c φ O U f h g).symm.trans (s.property g)
  let restore := fun s : (VectorModel.run c φ O U f h).board.Answer =>
    back (layer c.image) (key c) (b := Fintype.card A.board.X) Nat.card_eq_fintype_card.le
      (live _ A.order S f).all (internal_all S) ok split meter A.board read s.val (good s)
  refine ⟨?_,LayerModuli.bill P d q,le_rfl,restore,?_,?_⟩
  · change Solver c φ f h
    intro u T r
    exact meter.erase r
  · intro s
    apply Subtype.ext
    exact erased (layer c.image) (key c) (b := Fintype.card A.board.X)
      Nat.card_eq_fintype_card.le (live _ A.order S f).all (internal_all S)
      ok split meter A.board read s.val (good s)
  · rintro ⟨s,w⟩ t
    change s = none at t
    subst s
    exact ⟨rfl,rfl⟩

end QIso.LiftMeter

