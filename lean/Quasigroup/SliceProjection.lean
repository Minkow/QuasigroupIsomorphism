import Quasigroup.CommutatorJoins
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Algebra.Group.Pi.Basic

/-! Normal preimages of separate product factors. Surjectivity
onto the separate coordinates implies surjectivity on the product.
The kernel of the join is the join of the individual kernels. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Separation
open Subgroup
universe u v w
variable {G : Type u} [Group G] {H K L T : Subgroup G}

variable {ι : Type w} {C : ι → Type v} [∀ i, Group (C i)] {π : G →* ∀ i, C i}
    {P : ι → Subgroup G}

theorem separate [H.Normal] {g : G} (m : g ∈ H ⊔ K) :
    ∃ x ∈ H, ∃ y ∈ K, x*y = g := by
  have t := Subgroup.mem_map_of_mem (QuotientGroup.mk' H) m
  rw [Subgroup.map_sup,(vanishes H H).mp le_rfl,bot_sup_eq] at t
  obtain ⟨y,my,eq⟩ := t
  exact ⟨g/y,QuotientGroup.eq_iff_div_mem.mp eq.symm,y,my,div_mul_cancel _ _⟩

structure Slices (π : G →* ∀ i, C i) (P : ι → Subgroup G) : Prop where
  normal : ∀ i, (P i).Normal
  off : ∀ i, ∀ g ∈ P i, ∀ j, i ≠ j → π g j = 1
  covers : ∀ i, ∀ a : C i, ∃ g ∈ P i, π g i = a

namespace Slices
variable (d : Slices π P)
include d

theorem join_normal (s : Finset ι) : (s.sup P).Normal := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.sup_empty]; infer_instance
  | @insert i s h ih =>
    rw [Finset.sup_insert]
    haveI := d.normal i
    exact @Subgroup.sup_normal _ _ _ _ (d.normal i) ih

theorem outside (s : Finset ι) {j : ι} (m : j ∉ s) {g : G} (k : g ∈ s.sup P) :
    π g j = 1 := by
  let e : G →* C j := (Pi.evalMonoidHom C j).comp π
  have le : s.sup P ≤ e.ker := Finset.sup_le (fun i h x mx => d.off _ _ mx _ (fun q => m (q ▸ h)))
  exact le k

theorem project (s : Finset ι) (a : ∀ i, C i) :
    ∃ g ∈ s.sup P, ∀ i ∈ s, π g i = a i := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1,Subgroup.one_mem _,by simp⟩
  | @insert i s m ih =>
    obtain ⟨g,hg,eg⟩ := ih
    obtain ⟨x,hx,ex⟩ := d.covers i (a i)
    rw [Finset.sup_insert]
    refine ⟨x*g,Subgroup.mul_mem _ (mem_sup_left hx) (mem_sup_right hg),fun j hj => ?_⟩
    rw [map_mul,Pi.mul_apply]
    rcases Finset.mem_insert.mp hj with rfl|h
    · rw [ex,d.outside s m hg,mul_one]
    rw [eg j h,d.off i x hx j (fun e => m (e.symm ▸ h)),one_mul]

theorem full [Fintype ι] : (Finset.univ.sup P).map π = ⊤ := by
  apply top_unique
  intro a _
  obtain ⟨g,h,e⟩ := d.project Finset.univ a
  exact ⟨g,h,funext fun i => e i (Finset.mem_univ _)⟩

end Slices
end QIso.Separation
