import Quasigroup.FromRows
import Quasigroup.GraphProjection

/-! Transport of every list, including the choice of its source
root. The map on slots is written in the same pullback convention as
the map on rows. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Glue.Active
open Gluing
universe u v w t s
variable {I : Type u} {J : Type w} {strip : J → Finset I} {p : ℕ} [Fact p.Prime]
    {G : Type t} [Group G] {B : Type s} [Group B] {π : G →* B}
    {E : I → Type v} [∀ i, AddCommGroup (E i)] [∀ i, Module (ZMod p) (E i)]
    {N : Kernel E π} {L : Rows (ZMod p) E strip}

open Module Finset
structure Slots (N : Kernel E π) (p : ℕ) [Fact p.Prime] [∀ i, Module (ZMod p) (E i)] where
  back : G → I → I
  id : back 1 = _root_.id
  mul : ∀ g h, back (g*h) = back h ∘ back g
  fixed : ∀ x, back (N.shift x) = _root_.id
  single : ∀ g : G, BlockMap (k := ZMod p) (E := E) (N.action p g) (back g)

namespace Laws
variable (U : Laws N L) (S : Slots N p)

theorem motion (g : G) :
    Motion L.boundary (N.action p g) (U.onD g) (S.back g) (U.back g) :=
  ⟨S.single g,L.moving _ _,U.intertwine g⟩

theorem scalar : letI := U.act; SMulCommClass G (ZMod p) (Space L.D) := by
  letI := U.act
  exact ⟨fun g c y => map_smul (U.onD g) c y⟩

abbrev Labels := Dual (ZMod p) (Space L.D)
abbrev Arrow := Labels (L := L) × ZMod p

def position : G →* Equiv.Perm (Arrow (L := L)) := by
  letI := U.act
  letI := U.scalar
  exact U.patch.perm

def transport (g : G) := (U.onD g⁻¹).dualMap

theorem formula (g : G) (l : Labels (L := L)) (t : ZMod p) :
    U.position g (l,t) = (U.transport g l,t + U.transport g l (U.err g)) := by
  letI := U.act
  letI := U.scalar
  rw [← U.patch_err g]
  rfl

variable [DecidableEq I] [DecidableEq J]

theorem images (g : G) (a : ℕ) (V : Finset I) :
    (U.transport g) '' listed L.boundary a (V.image (S.back g)) = listed L.boundary a V := by
  apply Set.Subset.antisymm
  · rintro _ ⟨l,hl,rfl⟩
    have e := (U.motion S g⁻¹).push hl
    rw [image_image,← S.mul,mul_inv_cancel,S.id,image_id] at e
    exact e
  intro l hl
  refine ⟨_,(U.motion S g).push hl,?_⟩
  ext y
  change l (U.onD g (U.onD g⁻¹ y)) = l y
  apply congrArg l
  rw [← LinearMap.comp_apply,← U.on_mul,mul_inv_cancel,U.on_id,LinearMap.id_apply]

def marked (L : Rows (ZMod p) E strip) (a : ℕ) (V : Finset I) (v : Space L.D) :=
  Patch.graph (listed L.boundary a V) v

def compares (g : G) (v w : Space L.D) (a : ℕ) :=
  ∀ V : Finset I, V.card ≤ 8*a → ∃ h, π h = π g ∧
    U.position h '' marked L a (V.image (S.back g)) v = marked L a V w

theorem detected [FiniteDimensional (ZMod p) (Space L.D)] (g : G) (v w : Space L.D) (a : ℕ) :
    U.compares S g v w a ↔
    U.err g + U.onD g v - w ∈ (Z L.boundary a).dualCoannihilator := by
  letI := U.act
  letI := U.scalar
  have e := U.layer.all_graphs g v w a (fun V => listed L.boundary a (V.image (S.back g)))
    (fun V _ => U.images S g a V)
  rw [Patch.defect,U.patch_err] at e
  exact e

omit [DecidableEq I] [DecidableEq J] in
theorem ignores (z : Space E) (V : Finset I) (hz : ∀ i ∈ V, z i = 0)
    (a : ℕ) {l : Labels (L := L)} (h : l ∈ listed L.boundary a V) (t : ZMod p) :
    U.position (N.shift z) (l,t) = (l,t) := by
  letI := U.act
  letI := U.scalar
  have e := U.layer.kernel_shift z l t
  rw [h.2 z hz,sub_zero] at e
  exact e

end Laws
end QIso.Glue.Active
