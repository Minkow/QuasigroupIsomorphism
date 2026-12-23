import Quasigroup.FibreTrailReach
import Quasigroup.FibreTrailRecover

/-! Fix all recovery maps before assigning row functionals. The correction operator vanishes on boundaries of vectors zero at the common coordinates and is the identity modulo the boundary image. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FibreTrail
open Finset Module Gluing Glue Glue.Family
universe u v w
variable {α : Type u} [Fintype α] {P : Table α} {V : Family P} {h a : ℕ}
    {k : Type v} [Field k] {E : V.Names → Type w} [∀ i, AddCommGroup (E i)]
    [∀ i, Module k (E i)] {L : V.Equations a k E}
set_option maxHeartbeats 1700000
set_option synthInstance.maxSize 16500

structure Recovery (L : V.Equations a k E) (U : Finset V.Names) (h : ℕ) where
  R : V.Names → Finset (V.Strip a)
  size : ∀ i, (R i).card ≤ 2*h+1
  B : Space L.D →ₗ[k] Space E
  localizes : ∀ i x, (∀ j ∈ R i, x j = 0) → B x i = 0
  agrees : ∀ x, (∀ i ∈ U, x i = 0) → B (L.boundary x) = x

theorem build [DecidableEq α] (r : Retained L) (size : 3 ≤ a) {G : Finset V.Names}
    (old : V.zero ∈ G) (A : Finset α) (start : ∀ x ∈ A, V.label x ∈ G)
    (cover : 2^h*A.card ≥ Fintype.card α) :
    ∃ S : Finset V.Names, S.card ≤ h ∧ Nonempty (Recovery L (G ∪ S) h) := by
  obtain ⟨S,hs,u⟩ := reach r size old A start cover
  choose R small f using u
  choose b zero ok using fun i => recover (f i)
  exact ⟨S,hs,⟨⟨R,small,LinearMap.pi b,zero,fun x e => funext fun i => ok i x e⟩⟩⟩

namespace Recovery
variable {U : Finset V.Names} (C : Recovery L U h)

def fix := LinearMap.id - L.boundary.comp C.B

theorem eval (x : Space L.D) : C.fix x = x - L.boundary (C.B x) := rfl

theorem kill (x : Space E) (h : ∀ i ∈ U, x i = 0) : C.fix (L.boundary x) = 0 := by
  rw [C.eval,C.agrees x h,sub_self]

theorem preserves (l : Dual k (Space L.D)) (hl : L.boundary.dualMap l = 0) :
    C.fix.dualMap l = l := by
  apply LinearMap.ext
  intro x
  rw [LinearMap.dualMap_apply,C.eval,map_sub]
  have e : l (L.boundary (C.B x)) = 0 := LinearMap.congr_fun hl _
  rw [e,sub_zero]

end Recovery

end QIso.FibreTrail

