import Quasigroup.SparseRotationString

/-! Equality of original position colors is exactly equality of the sparse tags and the affine constraints on live rows. The modulus only needs to annihilate the translation group. -/
set_option autoImplicit false
namespace QIso.SparseRotation
open Short Shifts PhaseScan FlagScan
attribute [local instance] PhaseScan.residueOrder
universe u v w t r
variable {n : ℕ} [NeZero n] {G : Type u} [Group G] {X : Type v} [MulAction G X]
    [DecidableEq X] [Fintype X] {Z : Type t} [LinearOrder Z] {S : List G} {B : Deck X}
set_option maxHeartbeats 720000

variable {A : Type w} [AddCommGroup A] [AddAction A X]
    {d : Shifts.Normalizer G A X} (r : d.Represents (groupOf S))
include r

variable [Finite A] [Module (ZMod n) A]

theorem equivalent (f h : X → Z) (g : G) :
    (action r n B).Exact (paint n B S f) (paint n B S h) g ↔
      ∀ x, f x = h (g • x) := by
  rw [←d.reads_match (n := n)]
  constructor
  · rintro ⟨v,w⟩ i
    obtain ⟨a,rfl⟩ := (model r n B).surjective i
    exact (local_iff r a f h g).mpr ⟨v a,w a⟩
  intro u
  exact ⟨fun a => ((local_iff r a f h g).mp (u _)).1,
    fun a => ((local_iff r a f h g).mp (u _)).2⟩

end QIso.SparseRotation

