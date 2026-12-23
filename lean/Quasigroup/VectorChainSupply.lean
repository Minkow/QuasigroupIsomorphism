import Quasigroup.VectorChainOne
import Quasigroup.VectorModelScheduled

/-! A prime-field policy can replace the reference solver on this exact graph. The order bound refers to the original group, while the position bound refers to the input to this step. -/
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

noncomputable def supply {z M : ℕ} (pol : Adic.Policy G z d M)
    (room : Nat.card G ≤ 2^z) (limit : A.board.degree ≤ M) :
    (one cap ok A q a gen fix small).route.need := by
  letI := A.order.dec
  letI := units cap q
  letI := order cap q
  let c : Certified (∏ i, LayerModuli.parts P d q i) A.order S := certify A.order a gen fix
  change Solver c (VectorModel.project (LayerModuli.parts P d q)) A.board.source A.board.target
  intro u Y r
  exact scheduled c A.board.source A.board.target ok pol (LayerModuli.coprime cap q) room limit (digits cap q) r

end QIso.VectorChain

