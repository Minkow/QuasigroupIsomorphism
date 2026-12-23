import Quasigroup.AxisStepsCommute

/-! A generated subgroup of a direct product replaces a homomorphic splitting. Only individual generator factorizations are requested. The projection on the original subgroup is onto. -/
set_option autoImplicit false
namespace QIso.AxisSteps
open Gluing Tensor Short Schreier Glue Subgroup Mixed
universe u v w
variable {G : Type u} [Group G] {V : Type v} [AddCommGroup V] [DistribMulAction G V]
    {H K : Subgroup G} {p N : ℕ}
set_option maxHeartbeats 980000
structure Pair (H K : Subgroup G) where
  atG : G → ↥H × ↥K
  law : ∀ g, g = (atG g).1.val * (atG g).2.val

namespace Pair
variable (r : Pair H K) (S : List G)

def pack : List (↥(groupOf S) × ↥H × ↥K) :=
  (internal S).map fun g => (g,r.atG g.val)

abbrev joint := groupOf (r.pack S)

def source : r.joint S →* groupOf S := (MonoidHom.fst _ _).comp (r.joint S).subtype
def rest : r.joint S →* ↥H × ↥K := (MonoidHom.snd _ _).comp (r.joint S).subtype
def first : r.joint S →* H := (MonoidHom.fst _ _).comp (r.rest S)
def second : r.joint S →* K := (MonoidHom.snd _ _).comp (r.rest S)

theorem size : (r.pack S).length = S.length := by simp [pack,internal]

theorem onto : Function.Surjective (r.source S) := by
  have all : (r.joint S).map (MonoidHom.fst _ _) = ⊤ := by
    rw [joint,←Sims.project,pack,List.map_map]
    change groupOf ((internal S).map id) = ⊤
    rw [List.map_id,internal_all]
  intro x
  obtain ⟨g,m,e⟩ := show x ∈ (r.joint S).map (MonoidHom.fst _ _) from all.ge (mem_top _)
  exact ⟨⟨g,m⟩,e⟩

end Pair

noncomputable def pairOf {Y : Type*} [Group Y] (π : G →* Y) (full : H.map π = ⊤) :
    Pair H π.ker := by
  have h (g : G) : ∃ x : H, π x.val = π g := by
    obtain ⟨x,m,e⟩ := show π g ∈ H.map π from full.ge (mem_top _)
    exact ⟨⟨x,m⟩,e⟩
  choose x hx using h
  exact ⟨fun g => (x g,⟨(x g).val⁻¹ * g,by rw [MonoidHom.mem_ker,map_mul,map_inv,hx,inv_mul_cancel]⟩),
    fun g => (mul_inv_cancel_left _ _).symm⟩

end QIso.AxisSteps

