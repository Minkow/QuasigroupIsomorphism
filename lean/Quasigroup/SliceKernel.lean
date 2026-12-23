import Quasigroup.SliceProjection
import Quasigroup.CentralProduct
import Quasigroup.TinyNormal
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! The final central layer may be taken only once, after the
entire nilpotent product. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Separation
open Subgroup
universe u v w
variable {G : Type u} [Group G] {H K L T : Subgroup G}

variable {ι : Type w} {C : ι → Type v} [∀ i, Group (C i)] {π : G →* ∀ i, C i}
    {P : ι → Subgroup G}

namespace Slices
variable (d : Slices π P)
include d

theorem disjoint (s : Finset ι) {i : ι} (out : i ∉ s) {x y : G}
    (a : x ∈ P i) (b : y ∈ s.sup P) (m : x*y ∈ π.ker) : x ∈ π.ker ∧ y ∈ π.ker := by
  rw [MonoidHom.mem_ker,map_mul] at m
  have e : π x = 1 := by
    funext j
    by_cases h : i = j
    · subst j
      have t := congrFun m i
      rw [Pi.mul_apply,d.outside s out b,mul_one] at t
      exact t
    exact d.off _ _ a _ h
  rw [e,one_mul] at m
  exact ⟨e,m⟩

theorem split (s : Finset ι) :
    s.sup P ⊓ π.ker = s.sup (fun i => P i ⊓ π.ker) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s m ih =>
    rw [Finset.sup_insert,Finset.sup_insert,←ih]
    apply le_antisymm
    · intro g h
      haveI := d.normal i
      obtain ⟨x,hx,y,hy,rfl⟩ := separate (show g ∈ P i ⊔ s.sup P from h.1)
      obtain ⟨a,b⟩ := d.disjoint s m hx hy h.2
      exact Subgroup.mul_mem _ (mem_sup_left ⟨hx,a⟩) (mem_sup_right ⟨hy,b⟩)
    exact sup_le (inf_le_inf_right _ le_sup_left) (inf_le_inf_right _ le_sup_right)

end Slices

theorem join_normal {P : ι → Subgroup G} (normal : ∀ i, (P i).Normal) (s : Finset ι) :
    (s.sup P).Normal := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.sup_empty]; infer_instance
  | @insert i s _ ih =>
    rw [Finset.sup_insert]
    exact @Subgroup.sup_normal _ _ _ _ (normal i) ih

theorem sum_classes (normal : ∀ i, (P i).Normal) {m : ι → ℕ} (c : ∀ i, ClassLE (P i) (m i))
    (s : Finset ι) : ClassLE (s.sup P) (∑ i ∈ s, m i) := by
  induction s using Finset.induction_on with
  | empty => simpa using ClassLE.trivial (G := G)
  | @insert i s a ih =>
    haveI := normal i
    haveI := join_normal normal s
    rw [Finset.sup_insert,Finset.sum_insert a]
    exact (c i).join ih

theorem join_central [T.Normal] (le : ∀ i, ⁅P i,(⊤ : Subgroup G)⁆ ≤ T) (s : Finset ι) :
    ⁅s.sup P,(⊤ : Subgroup G)⁆ ≤ T := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s _ ih =>
    rw [Finset.sup_insert]
    exact join_iff.mpr ⟨le i,ih⟩

end QIso.Separation
