import Quasigroup.FormScanCheck
import Quasigroup.Sesquilinear

/-! Interpret the predicate on the reference space, without assuming a bilinear rather than a semilinear first argument. -/
set_option autoImplicit false
namespace QIso.FormScan
open CyclicScan Short Module FlagScan Schreier
universe u v w
open CyclicField KeySpace
variable {G : Type u} [Group G] {X : Type v} [AddCommGroup X] [DistribMulAction G X]
    (S : List G) (D : Data G X)
set_option maxHeartbeats 720000
variable {Y : Type v} [AddCommGroup Y] {K : Type w} [Field K] [Module K Y]
    {ρ : G →* AddAut Y} (M : Data.Model D Y K ρ)

structure Regular (ρ : G →* AddAut Y) (Z : Y → Y → K) : Prop where
  reg : ∀ x, (∀ y, Z x y = 0) → x = 0
  fixed : ∀ g : G, ∀ x y, Z (ρ g x) (ρ g y) = Z x y
  left : ∀ x z y, Z (x+z) y = Z x y + Z z y
  right : ∀ x y z, Z x (y+z) = Z x y + Z x z
  scale : ∀ c : K, ∀ x y, Z x (c • y) = c * Z x y

def encode (Z : Y → Y → K) : Table D.V := fun x y => M.code (Z (M.e x) (M.e y))

theorem valid (Z : Y → Y → K) (r : Regular ρ Z) : Valid S D (encode D M Z) := by
  refine ⟨?_,fun _ _ => M.mem _,?_,?_,?_,?_⟩
  · intro x nx
    by_contra! e
    apply nx
    apply M.e.injective
    rw [map_zero]
    apply r.reg
    intro y
    obtain ⟨z,rfl⟩ := M.e.surjective y
    exact M.injective ((e z).trans (map_zero _).symm)
  · intro g _ x y
    simp only [encode,M.equivariant,r.fixed]
  · intro x z y
    simp only [encode,map_add,r.left]
  · intro x y z
    simp only [encode,map_add,r.right]
  · intro c m x y
    obtain ⟨a,rfl⟩ := (M.all _).mp m
    simp only [encode,M.acts,r.scale,M.product]

variable (O : Sesqui.Form K Y)

theorem form (fix : ∀ (g : G) x y, O (ρ g x) (ρ g y) = O x y) :
    Regular ρ O.val := ⟨O.reg,fix,O.add_left,O.add,O.scale⟩

end QIso.FormScan

