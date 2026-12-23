import Quasigroup.GraphCoverPeel
import Quasigroup.PlotSparse

/-! When the center sets transport, their lists agree up to permutation. No equality between two local enumeration orders is assumed. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.GraphCover
open Finset Filter Fourier Energy Forecast
open Cluster.Paper Numbering.Paper
universe u v w i j t
variable {T W d n k a b l r : ℕ} {η ζ : ℝ}
open Plot Palette Concentration
variable {s t : Shape.{u}} {B C : Block.{u}} {J : Type w}
    (H : Finset J)

variable (b : B.V ≃+ C.V) (e : Move s t) {M : Finset (Cell s →+ B.V)}
    {N : Finset (Cell t →+ C.V)} (pair : Cluster.Paired e.act b M N)
include pair

theorem perm : (M.toList.map (Sparse.push e.act b)).Perm N.toList := by
  apply (List.perm_ext_iff_of_nodup
    (M.nodup_toList.map (Sparse.push e.act b).injective) N.nodup_toList).mpr
  intro f
  obtain ⟨g,rfl⟩ := (Sparse.push e.act b).surjective f
  rw [List.mem_map,Finset.mem_toList]
  constructor
  · rintro ⟨h,v,u⟩
    have w := (Sparse.push e.act b).injective u
    subst h
    exact (pair g).mp (mem_toList.mp v)
  exact fun y => ⟨g,mem_toList.mpr ((pair g).mpr y),rfl⟩

theorem extend {a : Plan s} {c : Plan t} (v : (a.names.map e.send).Perm c.names) :
    ((Plan.step M a).names.map (Move.cons b e).send).Perm (Plan.step N c).names := by
  have x := (perm b e pair).map (Chart.last (B := C))
  have y := v.map (Chart.old (B := C))
  rw [List.map_map] at x y
  simp only [Plan.names,List.map_append,List.map_map]
  exact x.append y

end QIso.GraphCover

