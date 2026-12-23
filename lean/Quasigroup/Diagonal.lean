import Mathlib.Tactic.Group
import Mathlib.GroupTheory.Subgroup.Simple
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.Algebra.Group.Subgroup.Pointwise
import Mathlib.Data.Finset.Max

/-!
# Subdirect rows are determined by their pairs (§§7 and 8)

Instead of choosing diagonal isomorphisms, we prove the exact property
used by the lifting algorithm. A tuple belongs to the image if and only
if each pair belongs to the corresponding two-coordinate image.
-/
set_option autoImplicit false
namespace QIso.Diagonal
open Subgroup Finset
universe u v w
variable {G : Type u} [Group G] {V : Type v} [Group V]

def Nonabelian (V : Type v) [Group V] := ∃ x y : V, x*y ≠ y*x

theorem perfect [IsSimpleGroup V] (h : Nonabelian V) :
    ⁅(⊤ : Subgroup V), (⊤ : Subgroup V)⁆ = ⊤ := by
  have norm : (⁅(⊤ : Subgroup V), (⊤ : Subgroup V)⁆ : Subgroup V).Normal := inferInstance
  rcases norm.eq_bot_or_eq_top with zero | full
  · obtain ⟨x,y,ne⟩ := h
    have e := commutator_mem_commutator (mem_top x) (mem_top y)
    rw [zero, mem_bot] at e
    exact (ne (commutatorElement_eq_one_iff_mul_comm.mp e)).elim
  · exact full

theorem centerless [IsSimpleGroup V] (h : Nonabelian V) : Subgroup.center V = ⊥ := by
  have norm : (Subgroup.center V).Normal := inferInstance
  rcases norm.eq_bot_or_eq_top with zero | full
  · exact zero
  · obtain ⟨x,y,ne⟩ := h
    exact (ne (Subgroup.mem_center_iff.mp (show y ∈ Subgroup.center V by rw [full]; trivial)
      x)).elim

/-- The conjugation action determines an element of a centerless group. -/
theorem unique_inner [IsSimpleGroup V] (h : Nonabelian V) {a b : V}
    (same : ∀ x, a*x*a⁻¹ = b*x*b⁻¹) : a = b := by
  have hc : b⁻¹*a ∈ Subgroup.center V := by
    apply Subgroup.mem_center_iff.mpr
    intro x
    calc
      _ = b⁻¹ * (b*x*b⁻¹) * a := by group
      _ = b⁻¹ * (a*x*a⁻¹) * a := by rw [same]
      _ = _ := by group
  rw [centerless h, mem_bot, inv_mul_eq_one] at hc
  exact hc.symm

/-- Two normal subgroups projecting onto a perfect group still project
onto it after intersection. -/
theorem intersection (f : G →* V) (A B : Subgroup G) [A.Normal] [B.Normal]
    (perf : ⁅(⊤ : Subgroup V), (⊤ : Subgroup V)⁆ = ⊤)
    (ha : A.map f = ⊤) (hb : B.map f = ⊤) : (A ⊓ B).map f = ⊤ := by
  apply top_unique
  have h := Subgroup.map_mono (f := f) (Subgroup.commutator_le_inf A B)
  rwa [Subgroup.map_commutator, ha, hb, perf] at h

/-- An arbitrary finite number of normal kernels may be intersected.
This is also the iterated-commutator step for the block action in §8. -/
theorem many {ι : Type*} (S : Finset ι) (f : G →* V) (K : ι → Subgroup G)
    (onto : Function.Surjective f) (normal : ∀ i, (K i).Normal)
    (perf : ⁅(⊤ : Subgroup V), (⊤ : Subgroup V)⁆ = ⊤)
    (full : ∀ i ∈ S, (K i).map f = ⊤) :
    (⨅ i ∈ S, K i : Subgroup G).map f = ⊤ := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using Subgroup.map_top_of_surjective f onto
  | @insert i S hi ih =>
    letI : (K i).Normal := normal _
    letI : (⨅ j ∈ S, K j : Subgroup G).Normal :=
      normal_iInf_normal fun j => normal_iInf_normal fun _ => normal _
    rw [Finset.iInf_insert]
    exact intersection _ _ _ perf (full i (mem_insert_self _ _))
      (ih fun j hj => full j (mem_insert_of_mem hj))

theorem forced_value {W : Type w} [Group W] {f : G →* V} {g : G →* W}
    (dep : g.ker ≤ f.ker) {x y : G} (e : g x = g y) : f x = f y := by
  have h : x⁻¹*y ∈ g.ker := by rw [MonoidHom.mem_ker, map_mul, map_inv, e, inv_mul_cancel]
  have := dep h
  rwa [MonoidHom.mem_ker, map_mul, map_inv, inv_mul_eq_one] at this

variable {I : Type w} {K : I → Type v} [∀ i, Group (K i)] [∀ i, IsSimpleGroup (K i)]
  (π : ∀ i, G →* K i) (onto : ∀ i, Function.Surjective (π i))
  (nonab : ∀ i, Nonabelian (K i))

include onto nonab in
theorem realize (S : Finset I) (x : ∀ i, K i)
    (pairs : ∀ i j, ∃ g : G, π i g = x i ∧ π j g = x j) :
    ∃ g : G, ∀ i ∈ S, π i g = x i := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨1, by simp⟩
  | @insert i S hi ih =>
    obtain ⟨g, hg⟩ := ih
    by_cases dep : ∃ j ∈ S, (π j).ker ≤ (π i).ker
    · obtain ⟨j, hj, le⟩ := dep
      obtain ⟨g', gi, gj⟩ := pairs i j
      have new := (forced_value le ((hg j hj).trans gj.symm)).trans gi
      exact ⟨g, by simpa only [Finset.forall_mem_insert] using And.intro new hg⟩
    · have full : ∀ j ∈ S, ((π j).ker).map (π i) = ⊤ := by
        intro j hj
        have hnorm : ((π j).ker).Normal := inferInstance
        exact (hnorm.map (π i) (onto i)).eq_bot_or_eq_top.resolve_left
          (fun zero => dep ⟨j, hj, (Subgroup.map_eq_bot_iff _).mp zero⟩)
      have hall := many S (π i) (fun j => (π j).ker) (onto i)
        (fun _ => inferInstance) (perfect (nonab i)) full
      have hit : (π i g)⁻¹ * x i ∈ (⨅ j ∈ S, (π j).ker : Subgroup G).map (π i) := by
        rw [hall]; trivial
      obtain ⟨t, ht, eq⟩ := Subgroup.mem_map.mp hit
      refine ⟨g*t, ?_⟩
      rw [Finset.forall_mem_insert]
      constructor
      · rw [map_mul, eq, mul_inv_cancel_left]
      · intro j hj
        have z := Subgroup.mem_iInf.mp (Subgroup.mem_iInf.mp ht j) hj
        rw [map_mul, hg j hj, MonoidHom.mem_ker.mp z, mul_one]

include onto nonab in
theorem pairs_exact [Fintype I] (x : ∀ i, K i) :
    (∃ g : G, ∀ i, π i g = x i) ↔
      ∀ i j, ∃ g : G, π i g = x i ∧ π j g = x j := by
  constructor
  · rintro ⟨g, hg⟩ i j
    exact ⟨g, hg i, hg j⟩
  · intro pairs
    obtain ⟨g, hg⟩ := realize π onto nonab univ x pairs
    exact ⟨g, fun i => hg i (mem_univ _)⟩

end QIso.Diagonal
