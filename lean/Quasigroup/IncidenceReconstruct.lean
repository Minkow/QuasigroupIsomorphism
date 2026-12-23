import Quasigroup.IncidencePair
import Quasigroup.SyntheticLineModel

/-! Testing span in the recovered coordinates returns the given line relation on every triple. The input is just a point list and a Boolean relation. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Geometry.Incidence
open Synthetic Finset
variable {P : Space} {a b c x y z : P.X} {h : Horizon P}
  {i j k o i' j' k' : Pt h} {p q : Dir h}
  {E : Data P.X} {T : Board P.X}

open Synthetic.Vec
set_option synthInstance.maxHeartbeats 120000
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 660000
variable {U V : Vec h} {A B : K h}

open Submodule

theorem rescale {D Z : Type} [DivisionRing D] [AddCommGroup Z] [Module D Z]
    {r s t : D} (a : r ≠ 0) (b : s ≠ 0) (c : t ≠ 0) (u v w : Z) :
    t • w ∈ span D ({r • u,s • v} : Set Z) ↔ w ∈ span D ({u,v} : Set Z) := by
  rw [Submodule.smul_mem_iff _ c]
  have e : span D ({r • u,s • v} : Set Z) = span D ({u,v} : Set Z) := by
    apply le_antisymm <;> apply span_le.mpr <;>
      simp only [Set.insert_subset_iff,Set.singleton_subset_iff,SetLike.mem_coe]
    · rw [Submodule.smul_mem_iff _ a,Submodule.smul_mem_iff _ b]
      exact ⟨subset_span (by simp),subset_span (by simp)⟩
    rw [← Submodule.smul_mem_iff _ a,← Submodule.smul_mem_iff _ b (x := v)]
    exact ⟨subset_span (by simp),subset_span (by simp)⟩
  rw [e]

theorem Frame.contains (b : Frame h) (g : Ready h T) (x y z : P.X) :
    T.contains b.o.val b.e.val x y z = true ↔ On x y z := by
  obtain ⟨a,r,m⟩ := b.reads_repr g x
  obtain ⟨d,s,n⟩ := b.reads_repr g y
  obtain ⟨e,t,k⟩ := b.reads_repr g z
  unfold Board.contains
  rw [m,n,k]
  exact (b.test g _ _ _).trans ((rescale r s t _ _ _).trans (every_line b.o x y z).symm)

theorem reconstruct (d : Correct P E) (x y z : P.X) :
    verify E x y z = E.line x y z := by
  obtain ⟨T,m,h,g⟩ := d.start
  obtain ⟨b,n⟩ := g.base
  unfold verify
  rw [m]
  simp only [n]
  exact Bool.eq_iff_iff.mpr ((b.contains g x y z).trans (d.test x y z).symm)

end QIso.Geometry.Incidence

