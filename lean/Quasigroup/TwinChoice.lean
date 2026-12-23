import Quasigroup.TwinIndependent
import Quasigroup.TwinAligned

/-! Select one coordinate description for the whole pair. A test
for the independent case can be supplied without deciding membership in a
subgroup of abstract automorphisms. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Twins
open Subgroup Moving Signed Parabolic Parabolic.Side Detection Tensor
universe u v w t i j
variable {G : Type u} [Group G] {A : Type v} [Group A] {B : Type w} [Group B]
  {R : Subgroup A} {S : Subgroup B} {p : ℕ} [Fact p.Prime] {m n L k : ℕ}
  {X : Type t} [AddCommGroup X] [Module (ZMod p) X]
  {Y : Type j} [AddCommGroup Y] [Module (ZMod p) Y]

set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 620000

variable {q : ℕ} {ρ : A →* AddAut X} {σ : B →* AddAut Y}

namespace Profile
variable (F : Profile.{v,t,i} p ρ m q k) (H : Profile.{w,j,i} p σ m q k)
  [Finite G] [Finite A] [Finite B] (T : Pair G A B)
  [DistribMulAction G X] [DistribMulAction G Y]
  (a : Through T.x ρ) (b : Through T.y σ)

abbrev Match := ∀ α, F.Transport H α

variable (identify : F.Match H)
  (free : Bool) (correct : free = true ↔ (F.pair H T).Full)

def combine : Exhibit.{u,t,i,j} p G X Y m (q*q*(k*k)) :=
  if yes : free = true then F.independent H T a b (correct.mp yes)
  else F.aligned H T a b (mt correct.mpr yes) (identify _)

theorem combine_size : (F.combine H T a b identify free correct).s.length ≤
    F.gen.list.length + H.gen.list.length := by
  unfold combine
  split
  · rw [independent_size]
  · rw [aligned_size]; exact Nat.le_add_right _ _

end Profile

end QIso.Twins
