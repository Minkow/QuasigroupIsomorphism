import Quasigroup.IntervalAction

/-! Generation by all conjugation differences reduces to local
letters by telescoping. No invariance of the target subgroup is needed. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Weighted
open Subgroup Separation
universe u v w
variable {G : Type u} [Group G] {x y z : G}

variable {H : Subgroup G} [H.Normal] {i j k n s : ℕ}

variable {M : Type v} [AddCommGroup M] {f : G → M}

namespace Segment
variable (V : Segment H s n M)

open Corners
variable {I : Type w} [Fintype I] {B : Frame (AddMonoid.End M) I}

def fixesSpare (V : Segment H s n M) (B : Frame (AddMonoid.End M) I) :=
  {g | Fix B (V.rho g) ∧ ∃ i, Still B (V.rho g) i}

theorem delta (p : y ∈ closure (V.fixesSpare B)) (a : x ∈ H) :
    V.ad 1 (byElt y x) - V.ad 1 x ∈ AddSubgroup.closure (changeSet B V.L) := by
  let J := AddSubgroup.closure (changeSet B V.L)
  induction p using Subgroup.closure_induction generalizing x with
  | mem g m =>
    apply AddSubgroup.subset_closure
    exact ⟨_,V.entry (i := 1) (by decide) a,_,
      V.entry (i := 1) (by decide) (stable (i := 1) g a),_,m.1,m.2,V.equivariance (i := 1) g a,rfl⟩
  | one => simp [byElt]
  | mul g h _ _ p q =>
    have e : byElt (g*h) x = byElt g (byElt h x) := by simp [byElt,mul_assoc]
    rw [e,←sub_add_sub_cancel _ (V.ad 1 (byElt h x))]
    exact J.add_mem (p (stable (i := 1) h a)) (q a)
  | inv g _ p =>
    have e : byElt g (byElt g⁻¹ x) = x := by simp [byElt,mul_assoc]
    have k := J.neg_mem (p (stable (i := 1) g⁻¹ a))
    rwa [e,neg_sub] at k

theorem derived (le : H ≤ ⁅closure (V.fixesSpare B),H⁆) : Generated B V.L := by
  intro a m
  obtain ⟨x,h,rfl⟩ := V.rep (i := 1) (by decide) m
  have p := le h
  rw [Subgroup.commutator_def] at p
  have r := V.ad_read (i := 1) (by decide)
  refine r.on_closure ?_ _ ?_ p
  · rintro _ ⟨g,mg,y,my,rfl⟩
    exact commutator_le_right _ H (commutator_mem_commutator mg my)
  rintro _ ⟨g,mg,y,my,rfl⟩
  change V.ad 1 (byElt g y*y⁻¹) ∈ _
  rw [r.mul (stable (i := 1) g my) (H.inv_mem my),r.inv my,←sub_eq_add_neg]
  exact V.delta mg my

theorem rename (g : G) : Renames V.L (V.rho g) := by
  intro a m
  obtain ⟨x,h,rfl⟩ := V.rep (i := 1) (by decide) m
  exact ⟨_,V.entry (i := 1) (by decide) (stable g h),V.equivariance g h⟩

theorem reverse (g : G) : Reversible V.L (V.rho g) := by
  intro a m
  refine ⟨_,V.preserved g⁻¹ m,?_⟩
  rw [inv_inv,←mul_assoc,←mul_assoc,←map_mul,mul_inv_cancel,map_one,one_mul]

end Segment
end QIso.Weighted
