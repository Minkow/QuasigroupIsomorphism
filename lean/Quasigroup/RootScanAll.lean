import Quasigroup.RootScanList

/-! Multiplication of the second direction by a nonzero scalar is invertible. Thus the generated permutation group is the image of the entire elementary group. -/
set_option autoImplicit false
namespace QIso.RootScan
open CyclicScan Short Module FlagScan Schreier
universe u v w
open CyclicField FormScan
variable {G : Type u} [Group G] {X : Type v} [AddCommGroup X] [DistribMulAction G X]
    (S : List G) (D : Data G X)
set_option maxHeartbeats 720000
variable (B : FormScan.Table D.V) (U : D.V → D.V)
open Parabolic Hyperbolic PlaneScan
variable {Y Z : Type v} [AddCommGroup Y] [AddCommGroup Z]
    {K : Type v} [Field K] [Module K Y] [Module K Z] {ρ : G →* AddAut Y}
    (M : Data.Model D Y K ρ) (c : K) (O : Polar.Model K Y) {n : ℕ}
    (C : Polar.Chart O n)
    (nz : c ≠ 0) (t : ∀ x y, B x y = M.code (c * O.B (M.e x) (M.e y)))
variable (R : Points D) (listed : Lists D M c O C R)

variable [Nontrivial Y]
include nz t listed

theorem all :
    {g | g ∈ generators D B R} =
      mapRoot D M O C '' (Hyperbolic.roots O.s ([] : List (V (Fin n) K))) := by
  ext g
  rw [Set.mem_setOf_eq,member D B M c O C nz t R listed]
  constructor
  · rintro ⟨u,v,f,rfl⟩
    exact ⟨_,⟨u,O.s.σ c • v,by simp [Hyperbolic.Free],by simp [Hyperbolic.Free],f.right _,rfl⟩,rfl⟩
  · rintro ⟨_,⟨u,v,_,_,f,rfl⟩,rfl⟩
    have m : O.s.σ c ≠ 0 := (map_ne_zero_iff _ O.s.σ.injective).mpr nz
    refine ⟨u,(O.s.σ c)⁻¹ • v,f.right _,?_⟩
    exact congrArg (mapRoot D M O C) (by simp only [smul_inv_smul₀ m])

theorem generated : groupOf (generators D B R) =
    (elementaryGroup O.s (Fin n)).map (mapRoot D M O C) := by
  rw [groupOf,all D B M c O C nz t R listed,←MonoidHom.map_closure]
  rfl

end QIso.RootScan

