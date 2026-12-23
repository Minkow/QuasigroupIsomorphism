import Quasigroup.RayArithmetic

/-! Read an intersection simultaneously in two local coordinate
systems. The base point of the intersection is forced by incidence. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Projective.Patch
open Geometry Geometry.Rank Finset
universe u
variable {X : Type u} [DecidableEq X] {B : Frame X} {F G : Patch B}
    {x y z t v : F.V} {x' y' z' t' v' : G.V} {a b c : X}

def Shared (F G : Patch B) (x : F.V) (x' : G.V) :=
  ∃ d : X, F.Ray d x ∧ G.Ray d x'

namespace Shared

theorem swap (h : F.Shared G x x') : G.Shared F x' x := by
  obtain ⟨d,hd,q⟩ := h
  exact ⟨d,q,hd⟩

theorem read (h : F.Shared G x x') (hx : F.Ray a x) : G.Ray a x' := by
  obtain ⟨b,f,g⟩ := h
  rw [hx.same f]
  exact g

theorem move (hx : F.Shared G x x') (hy : F.Shared G y y') (hz : F.Ray c z)
    (line : Plane F.K x y z) : c ∈ G.area ∧ Plane G.K x' y' (G.f c) := by
  obtain ⟨a,ha,ha'⟩ := hx
  obtain ⟨b,hb,hb'⟩ := hy
  have e := (ha.plane hb hz).mpr line
  have hc := G.closed (insert_subset ha'.mem (singleton_subset_iff.mpr hb'.mem)) e
  exact ⟨hc,(ha'.plane hb' (G.given hc)).mp e⟩

theorem intersection (hx : F.Shared G x x') (hy : F.Shared G y y')
    (hz : F.Shared G z z') (ht : F.Shared G t t') (nz : v ≠ 0) (nz' : v' ≠ 0)
    (first : Plane F.K x y v) (second : Plane F.K z t v)
    (meet : ∀ w : G.V, Plane G.K x' y' w → Plane G.K z' t' w → ∃ k : G.K, k • v' = w) :
    F.Shared G v v' := by
  obtain ⟨d,hr⟩ := F.ray_of_ne nz
  obtain ⟨hd,m⟩ := hx.move hy hr first
  obtain ⟨k,eq⟩ := meet _ m (hz.move ht hr second).2
  have ne : k ≠ 0 := fun e => G.nz _ hd (eq.symm.trans (by rw [e,zero_smul]))
  exact ⟨d,hr,(G.given hd).transport
    ⟨k⁻¹,by rw [← eq,inv_smul_smul₀ ne]⟩ nz'⟩

/-- First find the opposite corner, then project its direction. -/
theorem parallelogram (ht : F.Shared G t t') (hx : F.Shared G x x') (hy : F.Shared G y y')
    (tx : F.Shared G (t+x) (t'+x')) (ty : F.Shared G (t+y) (t'+y'))
    (one : FreeThree F.K x y t) (two : FreeThree G.K x' y' t') :
    F.Shared G (t+(x+y)) (t'+(x'+y')) ∧ F.Shared G (x+y) (x'+y') := by
  have corner : F.Shared G (t+(x+y)) (t'+(x'+y')) :=
    tx.intersection hy ty hx one.sum_ne two.sum_ne
      ⟨1,1,by simp [add_assoc]⟩ ⟨1,1,by simp; abel⟩ (fun _ => two.intersect)
  refine ⟨corner,hx.intersection hy ht corner one.toFreeTwo.sum_ne two.toFreeTwo.sum_ne
    ⟨1,1,by simp⟩ ⟨-1,1,?_⟩ (fun _ => two.project)⟩
  rw [neg_one_smul,one_smul]
  abel

theorem affine_sum (ht : F.Ray c t) (ht' : G.Ray c t') (hx : F.Ray a x) (hx' : G.Ray a x')
    (hy : F.Ray b y) (hy' : G.Ray b y') (ne : a ≠ b) (fresh : ¬ B.N.Has {a,b} c)
    (tx : F.Shared G (t+x) (t'+x')) (ty : F.Shared G (t+y) (t'+y')) :
    F.Shared G (t+(x+y)) (t'+(x'+y')) ∧ F.Shared G (x+y) (x'+y') :=
  parallelogram ⟨_,ht,ht'⟩ ⟨_,hx,hx'⟩ ⟨_,hy,hy'⟩ tx ty
    (hx.triple hy ht ne fresh) (hx'.triple hy' ht' ne fresh)

end Shared
end QIso.Projective.Patch
