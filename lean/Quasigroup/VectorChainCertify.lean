import Quasigroup.VectorModelBounds
import Quasigroup.AbelianSection

/-! All uses of the abstract normal quotient are inside proofs. The program reads the numerator generators and their action on the current positions. -/
set_option autoImplicit false
namespace QIso.VectorChain
open Short Shifts FlagScan Separation VectorModel
universe u
variable {G : Type u} [Group G] {H N : Subgroup G} {S : List G}
    {P : Finset ℕ} {d : ℕ} (cap : Cap P d)
set_option maxHeartbeats 880000
set_option synthInstance.maxHeartbeats 140000
open NormalSection
variable [Finite G] [H.Normal] [N.Normal] {n : ℕ} [NeZero n] {X : Type u}
    [MulAction G X] [DecidableEq X] [Fintype X] (B : Deck X)
    (a : Abelian H N n) (gen : groupOf S = N) (fix : Kills H X)

include a gen fix

omit [Finite G] in
theorem certify : Certified n B S := by
  letI := a.comm
  letI := translate H N (X := X) fix
  have r : (a.normalize (X := X) fix).Represents (groupOf S) := by
    rw [gen]
    exact a.represents (X := X) fix
  exact certified r

theorem sound (c : Certified n B S) (f h : X → ℕ) (g : G) :
    (device c).Exact (paint n B S f) (paint n B S h) g ↔ ∀ x, f x = h (g • x) := by
  letI := a.comm
  letI := a.module
  letI := translate H N (X := X) fix
  have r : (a.normalize (X := X) fix).Represents (groupOf S) := by
    rw [gen]
    exact a.represents (X := X) fix
  exact reads r c f h g

end QIso.VectorChain

