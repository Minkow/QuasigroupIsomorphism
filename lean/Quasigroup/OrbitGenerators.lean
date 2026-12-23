import Quasigroup.OrbitClosure

/-! Each group element is a stored representative times a product
of the listed corrections. The correction subgroup is exactly K. -/
set_option autoImplicit false
namespace QIso.Schreier
open Short
universe u v
variable {G : Type u} [Group G]

variable {S T : List G} {K : Subgroup G} {test : G → Bool}

theorem Frame.same (h : Frame S K T) {x y : G}
    (hx : x ∈ T) (hy : y ∈ T) (rel : y⁻¹*x ∈ K) : x = y := by
  have sym : Symmetric (fun a b : G => b⁻¹*a ∉ K) := by
    intro a b ne r
    exact ne (by simpa only [mul_inv_rev,inv_inv] using K.inv_mem r)
  by_contra ne
  exact h.unique.forall sym hx hy ne rel

variable (ok : ∀ g, test g = true ↔ g ∈ K)
    (h : Frame S K T) (done : next test S T = none)
include ok done

theorem raw_le : groupOf (raw test S T) ≤ K := by
  apply (Subgroup.closure_le _).mpr
  rintro g hg
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hg
  exact (pick_mem ok done hx).2

abbrev factored (test : G → Bool) (S T : List G) (g : G) :=
  ∃ t ∈ T, t⁻¹*g ∈ groupOf (raw test S T)

theorem extend {s g : G} (hs : s ∈ letters S) (r : factored test S T g) :
    factored test S T (s*g) := by
  obtain ⟨t,ht,k⟩ := r
  have e : s*t ∈ edges S T := (edge _).mpr ⟨s,hs,t,ht,rfl⟩
  let u := pick test T (s*t)
  have q : u⁻¹*(s*t) ∈ groupOf (raw test S T) :=
    Subgroup.subset_closure (List.mem_map.mpr ⟨_,e,rfl⟩)
  refine ⟨u,(pick_mem ok done e).1,?_⟩
  simpa only [mul_assoc,mul_inv_cancel_left] using (groupOf (raw test S T)).mul_mem q k

include h

theorem factor {g : G} (hg : g ∈ groupOf S) : factored test S T g := by
  induction hg using Subgroup.closure_induction_left with
  | one => exact ⟨1,h.one,by rw [inv_mul_cancel]; exact Subgroup.one_mem _⟩
  | mul_left s hs _ _ ih =>
    exact extend ok done (List.mem_append_left _ hs) ih
  | inv_mul_cancel s hs _ _ ih =>
    exact extend ok done (List.mem_append_right _ (List.mem_map.mpr ⟨_,hs,rfl⟩)) ih

theorem generates (le : K ≤ groupOf S) : groupOf (raw test S T) = K := by
  apply le_antisymm (raw_le ok done)
  intro x hx
  obtain ⟨t,ht,hk⟩ := factor ok h done (le hx)
  have r : 1⁻¹*t ∈ K := by
    rw [inv_one,one_mul]
    simpa only [mul_inv_rev,inv_inv,mul_inv_cancel_left] using K.mul_mem hx
      (K.inv_mem (raw_le ok done hk))
  rw [h.same ht h.one r,inv_one,one_mul] at hk
  exact hk

end QIso.Schreier
