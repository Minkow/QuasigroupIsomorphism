import Quasigroup.SyntheticRead

/-! A multiplication entry is also a single incidence query. Zero and one are handled separately, since they do not produce a nontrivial ray. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Geometry.Synthetic
open Finset Rank

variable {P : Space} {a b c d e f g u v w x y z : P.X} {S T : Finset P.X}
variable {h : Horizon P} {i j k l o r s t i' j' k' l' o' r' s' t' : Pt h}
  {p q : Dir h}
variable {F G J : Equiv.Perm (Pt h)}

namespace Vec
variable {U V W : Vec h}
open Submodule
set_option synthInstance.maxHeartbeats 120000
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 760000

theorem scalar_entry (o : Pt h) (p : Dir h) (A : K h) (z : A ≠ 0) (t : A ≠ 1)
    (V : Vec h) (k : Pt h) :
    k ∈ candidates o.val (label o p 1).val (label o p A).val (evalAt o V) ↔
      evalAt o (A • V) = k := by
  have r := read_ray o p A z t
  obtain ⟨F,d,u,w⟩ := projective_motion r
  have c := ((w o).resolve_right fun e => e.left rfl).2
  have g := (projects_iff r F).mpr ⟨d,u,w⟩ (evalAt o V)
  have y : scalar d = A := by
    apply (label_bijective o p).1
    apply Subtype.ext
    rw [unit] at u
    exact (at_center d c (axis p)).trans u
  rw [← y] at g ⊢
  rw [at_center d c]
  have a := read_ray o p (scalar d) (y.symm ▸ z) (y.symm ▸ t)
  exact ⟨fun m => Extends.unique a (mem_filter.mp g).2 (mem_filter.mp m).2,
    fun e => e ▸ g⟩

theorem multiplication_entry (o : Pt h) (p : Dir h) (A B : K h) (z : A ≠ 0) (t : A ≠ 1)
    (k : Pt h) :
    k ∈ candidates o.val (label o p 1).val (label o p A).val (label o p B).val ↔
      (label o p (A * B)).val = k := by
  rw [label_mul,label_exact]
  exact scalar_entry o p A z t (B • axis p) k

theorem origins (o : Pt h) (p : Dir h) :
    (label o p 0).val = o ∧ (label o p 1).val = evalAt o (axis p) := by
  refine ⟨?_,unit o p⟩
  change evalAt o ((0 : K h) • axis p) = o
  rw [zero_smul,at_zero]

end Vec

end QIso.Geometry.Synthetic

