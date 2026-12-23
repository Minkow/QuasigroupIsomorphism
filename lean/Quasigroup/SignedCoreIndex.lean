import Quasigroup.SignedCoreAction
import Quasigroup.SignedWide

/-! The actual congruence group is at most a cubic vector-space
index above the elementary image. The quadratic correction is charged inside. -/
noncomputable section
set_option autoImplicit false
open scoped Classical TensorProduct
namespace QIso.Signed
open Parabolic Parabolic.Side Detection Tensor
universe u v w r l i j t m
variable {K : Type u} [Field K] {I : Type v} [DecidableEq I]
  {s : Shape K} {i j k a b c : I} {d e f : Side} {x y : K}

variable [Fintype I]

variable {G : Type w} [Group G] [DistribMulAction G (V I K)]


open Module Congruence Congruence.Pairing
variable {p : ℕ} [Fact p.Prime] [Module (ZMod p) K] [Finite K]
  {ψ : K →+ ZMod p} {form : Bool}
  {X : Type r} [AddCommGroup X] [Module (ZMod p) X]

variable [CharP K p]

set_option synthInstance.maxHeartbeats 120000
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 600000
open scoped CoreGroup
variable {F : Component s I G} {g : G}

theorem HasRoots.core_roots (h : HasRoots F form Set.univ)
    (top : F.region form Set.univ = ⊤) :
    HasRoots (fullCore p s I form) form Set.univ := by
  intro d e q i a j b ne x
  obtain ⟨g,_,n⟩ := h d e q i a j b ne x
  exact ⟨⟨_,Component.core (p := p) top g⟩,Subgroup.mem_top _,AddMonoidHom.ext
    (fun z => DFunLike.congr_fun n z)⟩

theorem HasRoots.core_sub (h : HasRoots F form Set.univ)
    (top : F.region form Set.univ = ⊤) :
    (fullCore p s I form).region form Set.univ ≤
      (action p G (Block I K)).range.subgroupOf (coreFrame p s I form).group := by
  apply (Subgroup.closure_le _).mpr
  rintro u ⟨m,d,e,i,j,x,q,a,b,ne,t⟩
  obtain ⟨g,_,n⟩ := h d e q i a j b ne x
  let y : CoreGroup p s I form := ⟨_,Component.core (p := p) top g⟩
  have hy : y = u := by
    apply (fullCore p s I form).same (Subgroup.mem_top _) m
    exact (show acts (V I K) y = push s d i (atom e j x) from
      AddMonoidHom.ext (fun z => DFunLike.congr_fun n z)).trans t.symm
  exact ⟨g,congrArg Subtype.val hy⟩

theorem HasRoots.core_index (h : HasRoots F form Set.univ)
    (top : F.region form Set.univ = ⊤) (size : 0 < Fintype.card I) :
    (action p G (Block I K)).range.relIndex (coreFrame p s I form).group ≤
      Nat.card (V I K)^3 := by
  letI : FiniteDimensional (ZMod p) (Block I K) := Module.Finite.of_finite
  letI := Congruence.Frame.finite (k := ZMod p) (V := Block I K)
  have v := (h.core_roots (p := p) top).wide_factor size
    (fun m g _ => CoreGroup.halves g m)
  have eq : (fullCore p s I form).D = ⊤ := rfl
  rw [eq,Subgroup.relIndex_top_right] at v
  exact (Subgroup.index_antitone (h.core_sub top)).trans v

end QIso.Signed
