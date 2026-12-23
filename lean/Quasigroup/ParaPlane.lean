import Quasigroup.ParaPrime

/-! Use the translates of the first half as points. Equality in the
coset action is exactly equality of the corresponding additive subgroups. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Parabolic
open Matrix
universe u v w
variable {K : Type u} [Field K] {I : Type v}
  {G : Type w} [Group G] [DistribMulAction G (V I K)] {g h : G} {x y : V I K}

def plane (I K : Type*) [Field K] [DistribMulAction G (V I K)] (g : G) :
    AddSubgroup (V I K) :=
  ((read .neg).comp (DistribMulAction.toAddMonoidHom (V I K) g⁻¹)).ker

theorem in_plane : x ∈ plane I K g ↔ (g⁻¹ • x).2 = 0 := Iff.rfl

theorem plane_iff : x ∈ plane I K g ↔ ∃ a : I → K, g • (a,(0 : I → K)) = x := by
  refine ⟨fun m => ⟨(g⁻¹ • x).1,?_⟩,?_⟩
  · rw [← show g⁻¹ • x = ((g⁻¹ • x).1,0) from Prod.ext rfl m,smul_inv_smul]
  rintro ⟨a,rfl⟩
  rw [in_plane,inv_smul_smul]

theorem plane_size (g : G) : Nat.card (plane I K g) = Nat.card (I → K) := by
  let e : plane I K g ≃ (I → K) := {
    toFun v := (g⁻¹ • v.val).1
    invFun a := ⟨_,plane_iff.mpr ⟨a,rfl⟩⟩
    left_inv v := Subtype.ext (by
      change g • ((g⁻¹ • v.val).1, (0 : I → K)) = _
      rw [←show g⁻¹ • v.val = ((g⁻¹ • v.val).1,0) from Prod.ext rfl v.property,smul_inv_smul])
    right_inv a := by dsimp only; rw [inv_smul_smul] }
  exact Nat.card_congr e

abbrev point (I K : Type*) [Field K] [DistribMulAction G (V I K)] (g : G) :
    G ⧸ fixHalf G I K := g

theorem same_plane :
    point I K g = point I K h ↔ plane I K g = plane I K h := by
  rw [point,point,QuotientGroup.eq]
  constructor
  · intro m
    ext v
    have e := m (h⁻¹ • v)
    rw [MulAction.mul_smul,smul_inv_smul] at e
    exact e
  intro e v
  have t : h • v ∈ plane I K g ↔ h • v ∈ plane I K h := by rw [e]
  rwa [in_plane,in_plane,inv_smul_smul,← MulAction.mul_smul] at t

theorem equal_plane [Finite I] [Finite K] (m : plane I K g ≤ plane I K h) :
    point I K g = point I K h :=
  same_plane.mpr (AddSubgroup.eq_of_le_of_card_ge m (by rw [plane_size,plane_size]))

theorem nonbase [Finite I] [Finite K] (m : point I K g ≠ point I K (1 : G)) :
    ∃ v ∈ plane I K g, v.2 ≠ 0 := by
  by_contra! no
  apply m
  apply equal_plane
  intro v h
  rw [in_plane,inv_one,one_smul]
  exact no v h

end QIso.Parabolic
