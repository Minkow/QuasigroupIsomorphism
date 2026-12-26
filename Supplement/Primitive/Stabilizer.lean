import Supplement.Primitive.Rows

/-!
# Projection of a point stabilizer

All projection images agree. A proper image already yields an
exponential degree lower bound. No coordinate subgroup can be
contained in the stabilizer, including when all images are full.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Primitive
open Subgroup Equiv Diagonal Factors Overlap
universe u v
variable {G T : Type u} [Group G] [Group T] {n r : ℕ}
open MulAction Soluble
variable {X : Type u} [MulAction G X] {M : Subgroup G} [M.Normal]
variable {q : M →* T} {x : X}

theorem antitone_index {A B : Subgroup G} [Finite G] (e : A ≤ B) : B.index ≤ A.index :=
  Nat.le_of_dvd (Nat.pos_of_ne_zero A.index_ne_zero_of_finite) (index_dvd_of_le e)

theorem conj_fixes {g : G} (e : g • x = x) {a : M} (p : a ∈ stabilizer M x) :
    conjugate M g a ∈ stabilizer M x := by
  change a.val • x = x at p
  change (g * a.val * g⁻¹) • x = x
  rw [mul_smul,mul_smul,inv_smul_eq_iff.mpr e.symm,p,e]

def viewed (q : M →* T) (x : X) := (stabilizer M x).map q

namespace Rows
variable (D : Rows q x)

theorem projection (i : Fin D.r) : (stabilizer M x).map (D.f i) = viewed q x := by
  apply le_antisymm
  · rintro _ ⟨y,k,rfl⟩
    exact ⟨_,conj_fixes (D.fixes i) k,rfl⟩
  rintro _ ⟨y,k,rfl⟩
  have v : (D.pick i)⁻¹ • x = x := inv_smul_eq_iff.mpr (D.fixes i).symm
  refine ⟨_,conj_fixes v k,?_⟩
  change row q (D.pick i) (conjugate M (D.pick i)⁻¹ y) = _
  rw [←row_mul,mul_inv_cancel]
  change q (conjugate M 1 y) = q y
  rw [map_one,MulAut.one_apply]

variable [IsSimpleGroup T]

def point := (stabilizer M x).map D.split.toMonoidHom

theorem coordinates (i : Fin D.r) :
    D.point.map (Pi.evalMonoidHom (fun _ => T) i) = viewed q x := by
  rw [point,map_map]
  exact D.projection i

theorem bound [Finite T] : (viewed q x).index ^ D.r ≤ D.point.index := by
  have t : D.point ≤ Subgroup.pi Set.univ (fun _ : Fin D.r => viewed q x) := by
    intro y m i _
    rw [←D.coordinates i]
    exact ⟨y,m,rfl⟩
  have v := antitone_index t
  simpa only [Subgroup.index_pi,Finset.prod_const,Finset.card_univ,Fintype.card_fin] using v

variable [IsPretransitive M X]

theorem degree_eq : D.point.index = Nat.card X := by
  refine ((stabilizer M x).index_map_equiv D.split).trans ?_
  rw [index_stabilizer,orbit_eq_univ,Set.ncard_univ]

include D in
theorem nontrivial_image (k : Nat.card X < Nat.card M) : viewed q x ≠ ⊥ := by
  intro t
  have e : stabilizer M x = ⊥ := by
    apply bot_unique
    intro y m
    apply mem_bot.mpr
    apply D.injective
    funext i
    have z := Subgroup.mem_map_of_mem (D.f i) m
    rw [D.projection,t,mem_bot] at z
    exact z.trans (map_one (D.f i)).symm
  have v := index_stabilizer M x
  rw [e,index_bot,orbit_eq_univ,Set.ncard_univ] at v
  exact k.ne v.symm

theorem absent (faith : Function.Injective (toPermHom G X)) (i : Fin D.r) :
    ¬ Contained D.point i := by
  intro h
  obtain ⟨u,ne⟩ := exists_ne (1 : T)
  let a := D.split.symm (Pi.mulSingle i u)
  have t : D.split a = Pi.mulSingle i u := D.split.apply_symm_apply _
  have c (y : M) : y⁻¹*a*y ∈ stabilizer M x := by
    have w : D.split (y⁻¹*a*y) = Pi.mulSingle i ((D.split y i)⁻¹*u*(D.split y i)) := by
      rw [map_mul,map_mul,map_inv,t]
      funext j
      by_cases e : j = i
      · subst j; simp
      simp [Pi.mulSingle_eq_of_ne e]
    apply (mem_map_iff_mem (f := D.split.toMonoidHom) D.split.injective).mp
    exact w.symm ▸ h _
  have l : a.val = 1 := by
    apply faith
    rw [map_one]
    apply Perm.ext
    intro z
    obtain ⟨y,rfl⟩ := exists_smul_eq M x z
    have e := mem_stabilizer_iff.mp (c y)
    rw [mul_smul,mul_smul,inv_smul_eq_iff] at e
    exact e
  have d := congrFun t i
  rw [show a = 1 from Subtype.ext l,map_one,Pi.one_apply,Pi.mulSingle_eq_same] at d
  exact ne d.symm

end Rows

end QIso.Supplement.Primitive
