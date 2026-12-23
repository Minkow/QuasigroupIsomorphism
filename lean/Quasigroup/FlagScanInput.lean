import Quasigroup.FlagScanIndex
import Quasigroup.FlagScanCore

/-! Every original list projects to a generating list of the matrix image. Compute the prime core directly. When all layers are narrow this is also the domain of every admissible trimmed section. -/
set_option autoImplicit false
namespace QIso.FlagScan
open Module Submodule CyclicScan Short Finest Gluing Tensor
universe u
variable {p : ℕ} [Fact p.Prime] {V : Type u} [AddCommGroup V] [Module (ZMod p) V]
  {G : Type u} [Group G] [DistribMulAction G V]
  {D : Submodule (ZMod p) V} (h : InvariantUnder G D.toAddSubgroup)
set_option maxHeartbeats 490000

open Clifford Tensor.Problem Tensor.Problem.NaturalAction
set_option synthInstance.maxHeartbeats 125000
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1200000


open PrimeCuts Subgroup
variable [Finite G] (D : Input G) (A : Deck D.V) (S : List G) (gen : groupOf S = ⊤)

omit [Finite G] in
include gen in
theorem maps_all : groupOf (S.map D.view) = ⊤ := by
  rw [Sims.project,gen,map_top_of_surjective _ D.onto]

def flagOf : Equipped D.p D.X D.V :=
  letI := A.present
  FlagScan.run D.p (S.map D.view) (maps_all D S gen) A.vectors.length D.V A (A.length D.p).ge

def keys : List D.X :=
  (flagOf D A S gen).kernelKeys A (S.map D.view)

theorem keys_exact :
    groupOf (keys D A S gen) = core D.p D.X ∧ 2^(keys D A S gen).length ≤ Nat.card D.X :=
  (flagOf D A S gen).kernel_exact A _ (maps_all D S gen) D.faithful

theorem no_trim {l : ℕ} (B : D.Answer l) (h : (flagOf D A S gen).narrow l = true) :
    groupOf (keys D A S gen) = B.cut.domain ∧ B.cut.ambient = core D.p D.X := by
  have z := B.below_first
  rw [(flagOf D A S gen).early D.faithful h,
    (flagOf D A S gen).flag.kernel_eq D.faithful] at z
  have inc : B.cut.ambient ≤ B.cut.domain := Subgroup.map_subtype_le _
  rw [(keys_exact D A S gen).1]
  exact ⟨le_antisymm (B.lower.trans inc) z,le_antisymm (inc.trans z) B.lower⟩
end QIso.FlagScan

