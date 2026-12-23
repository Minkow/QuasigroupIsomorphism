import Quasigroup.PrimeCutsBase

/-! Local membership from two supplied lists. Computation uses the length of the basis list and the input prime. The dimension theorem is used only for verification. -/
set_option autoImplicit false
namespace QIso.PrimeCuts
open Module Subgroup Tensor Tensor.Problem Clifford Finest Isolation
universe u v w
variable {G : Type u} [Group G] {l a b c : ℕ}
set_option synthInstance.maxHeartbeats 125000
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 900000

open Short Schreier
namespace Input
variable (D : Input G) [DecidableEq D.V]

def load (points : List D.V) (S : List D.X) : Sims.Reader D.X D.V :=
  Sims.prepare points (D.p^points.length) S

theorem load_basis (b : D.Basis) (S : List D.X) :
    D.load (D.vectors b) S = D.packed b S := by
  rw [load,D.vector_length]
  rfl

theorem load_correct (B : D.Answer l) (b : D.Basis) {S : List D.X}
    (gen : groupOf S = B.cut.domain) (g : D.X) :
    (D.load (D.vectors b) S).test g = true ↔ g ∈ B.cut.domain := by
  rw [D.load_basis,D.packed_exact,gen]

theorem build_price (b : D.Basis) (S : List D.X) :
    let m := D.d * D.p ^ D.d
    Sims.volume (D.vectors b) S m [] ≤ m * (S.length + 2*m*(m+1)) := by
  have h := Sims.volume_bound (D.vectors b) S (D.p ^ D.d)
  rw [D.vector_length] at h
  exact h

end Input

def testPrepared {G : Type u} [Group G] {I : Type u} (D : I → Input G)
    [∀ i, DecidableEq (D i).V] (order : List I)
    (T : ∀ i, Sims.Reader (D i).X (D i).V) (x : G) : Bool :=
  order.all fun i => (T i).test ((D i).view x)

end QIso.PrimeCuts

