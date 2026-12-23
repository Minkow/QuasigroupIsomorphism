import Quasigroup.KernelRestriction
import Quasigroup.DoubleDifferences

/-! Construct the final subgroup solver from the two-difference
witnesses on the kernel itself. The degree-two quotient is always
processed before this restriction. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Gluing
open Short Glue Schreier Tensor
universe u v w
variable {G : Type u} [Group G] {M : Type v} [AddCommGroup M] [DistribMulAction G M]
    {D : AddSubgroup M} {n b t : ℕ}

namespace Tail
open Moving Subgroup
variable {h : InvariantUnder G D} [Finite G] [Finite M]
    {H : Subgroup G} {I : Type w} {U : I → Subgroup G} {a : I → G}
    {J : Type*} {L : J → Subgroup G} {p : ℕ} [Fact p.Prime]

def from_blocks (h : InvariantUnder G D) [Module (ZMod p) D]
    (join : H = iSup L) (q : ∀ j, Quasi (L j))
    (T : ∀ i, Marker p H (U i) (a i))
    (hit : ∀ j, ∃ t : L j, t ∉ center (L j) ∧ t.val ∈ iSup U)
    (two : ∀ i j, ∃ t : L j, t ∉ center (L j) ∧
      ∀ x ∈ D, t.val • (a i • x-x) - (a i • x-x) = 0)
    (cost : p ≤ b) (cap : ∀ i, Nat.card (U i) ≤ b) (idx : H.index ≤ t) :
    Tail h (Module.finrank (ZMod p) D) b t := by
  letI := Section.subAction h
  have second : ∀ i j, ∃ u : L j, u ∉ center (L j) ∧
      ∀ x : D, u.val • (a i • x-x) - (a i • x-x) = 0 := by
    intro i j
    obtain ⟨u,w,k⟩ := two i j
    exact ⟨u,w,fun x => Subtype.ext (k x.val x.property)⟩
  let d := double_flag join q T hit second cost cap
  exact ⟨H,idx,d.choose,d.choose_spec.1,d.choose_spec.2⟩

omit [Finite M] [Finite G] in
theorem sent_generators (K : Subgroup G) (x : G) (a : Reply K) :
    (a.send K.subtype x).number = a.number := by
  cases a with
  | no => rfl
  | yes u S => exact Set.ncard_image_of_injective S K.subtype_injective

variable (T : Tail h n b t) (P : Patch G M)

omit [Finite M] in
theorem final_size (S : Set (P.through h)) (gen : Subgroup.closure S = ⊤) (v : D) :
    (T.finalStep P S gen v).val.number ≤ Nat.log2 (Nat.card (T.U P)) + (t-1) :=
  T.merge_size P _ _ v

def finish (w : M) (a : (P.bySpace h).Output w) : P.Solution w :=
  P.splitOnce h w a (T.finalStep P)

omit [Finite M] in
theorem finish_bound (w : M) (a : (P.bySpace h).Output w) :
    (T.finish P w a).val.number ≤ Nat.log2 (Nat.card (T.U P)) + (t-1) := by
  rcases a with ⟨_|⟨x,S⟩,ha⟩
  · exact Nat.zero_le _
  unfold finish Patch.splitOnce Patch.Reduction.finish
  dsimp only
  rw [sent_generators]
  exact T.final_size P _ _ _

end Tail
end QIso.Gluing
