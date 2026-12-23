import Quasigroup.TwinProfile
import Quasigroup.TwinWitness

/-! Check only the generators from the first active subgroup.
In a proper pair every element moving just that side is central. -/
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

open Short
omit [DistribMulAction G X] [DistribMulAction G Y] in
theorem independent_iff : (F.pair H T).Full ↔
    ∀ c ∈ F.gen.list, ∃ g, T.x g = c.val.val ∧ T.y g = 1 := by
  constructor
  · intro h c _
    obtain ⟨g,x,y⟩ := h c.val 1
    exact ⟨g.val,congrArg Subtype.val x,congrArg Subtype.val y⟩
  intro all
  by_contra bad
  have central : (⊤ : Subgroup F.U) ≤ (center F.R).comap F.U.subtype := by
    rw [← F.gen.generate]
    apply (Subgroup.closure_le _).mpr
    intro c hc
    obtain ⟨g,x,y⟩ := all c hc
    have u : g ∈ T.both F.R H.R := by
      change T.x g ∈ F.R ∧ T.y g ∈ H.R
      rw [x,y]
      exact ⟨c.val.property,H.R.one_mem⟩
    apply (F.pair H T).central F.quasi bad
    exact ⟨⟨g,u⟩,MonoidHom.mem_ker.mpr (Subtype.ext y),Subtype.ext x⟩
  obtain ⟨c,d,n⟩ := F.data.nonabelian
  exact n (Subtype.ext (mem_center_iff.mp
    (show d.val ∈ center F.R from central (mem_top d)) c.val))

end Profile

end QIso.Twins
