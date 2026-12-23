import Quasigroup.AxisFrameNest
import Mathlib.Logic.Equiv.Fintype

/-! Extend prescribed coordinates to a larger rectangle. The added coordinates may depend on the three chosen indices. -/
noncomputable section
set_option autoImplicit false
open scoped Classical Matrix
namespace QIso.AxisFrame
open Matrix Glue.Frame Module
universe u v w t s
variable {K : Type v} [Field K] {I : Type w}
    {N : Type t} {J : Type s}
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 14600
set_option synthInstance.maxHeartbeats 190000

open Function
variable (K) (e : I ↪ N)


theorem enlarge [Fintype J] [Fintype N] (v : I ↪ J)
    (room : Fintype.card J ≤ Fintype.card N) :
    ∃ z : J ↪ N, ∀ i, z (v i) = e i := by
  obtain ⟨u⟩ : Nonempty (J ↪ N) := Embedding.nonempty_of_card_le room
  let x := v.trans u
  let f := (Equiv.ofInjective x x.injective).symm.trans (Equiv.ofInjective e e.injective)
  refine ⟨u.trans f.extendSubtype.toEmbedding,fun i => ?_⟩
  change f.extendSubtype (x i) = _
  rw [Equiv.extendSubtype_apply_of_mem f _ (Set.mem_range_self i)]
  have h : (⟨x i,Set.mem_range_self i⟩ : Set.range x) =
      Equiv.ofInjective x x.injective i := rfl
  rw [h]
  simp only [f,Equiv.trans_apply,Equiv.symm_apply_apply]
  rfl

end QIso.AxisFrame

