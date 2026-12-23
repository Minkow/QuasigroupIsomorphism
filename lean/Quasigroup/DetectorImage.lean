import Quasigroup.DetectorHom

/-! Transport all the witnesses to an image at once. A collapse of several slots or unipotent subgroups has no effect on the bounds. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Detector
open Gluing Tensor AxisSteps Moving
universe u v w t i j
variable {G : Type u} [Group G] {H P : Subgroup G} {s : G}
    {V : Type v} [AddCommGroup V] [DistribMulAction G V]
    {X : Type w} [AddCommGroup X] [DistribMulAction H X]
    {A : Type i} [AddCommGroup A] [DistribMulAction H A]
    {R : Section H V X} {D E : AddSubgroup V}
    {p : ℕ} [Fact p.Prime]
attribute [local instance high] both mapsSMul
set_option maxHeartbeats 790000

variable {I : Type j} {J : Type t} {N : I → Space.{u,i} p H} {n : ℕ}

open Subgroup
variable {W : Type w} [Group W] (f : G →* W) (T : Marker p H P s)

namespace Table
variable {m : ℕ} (b : Table p m H J)

def map [Finite G] : Table p m (H.map f) J where
  U i j := (b.U i j).map f
  signs i j := f (b.signs i j)
  mark i j := descend f (b.mark i j)
  covers i := by
    rw [←Subgroup.map_iSup]
    exact map_mono (b.covers i)
  comm := by
    rintro i k e j l ⟨_,x,z,rfl⟩
    exact (show Commute (b.signs k j) x from b.comm i k e j l ⟨x,z⟩).map f
  size i j := by
    apply le_trans _ (b.size i j)
    apply Elementary.no_growth p (f.subgroupMap _)
    rintro ⟨_,x,z,rfl⟩; exact ⟨⟨x,z⟩,rfl⟩
  pos := b.pos

theorem passes_map [Finite G] [DistribMulAction W V] (e : ∀ (g : G) (x : V), f g • x = g • x)
    (z : b.passes V) : (b.map f).passes V := by
  intro a
  apply AddMonoidHom.ext
  intro x
  have h := DFunLike.congr_fun (z a) x
  change delta (f (b.signs 0 (a 0))) (delta (f (b.signs 1 (a 1))) (delta (f (b.signs 2 (a 2))) x)) = 0
  simp only [delta_apply,e]
  exact h

end Table

end QIso.Detector

