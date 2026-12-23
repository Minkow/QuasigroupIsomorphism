import Quasigroup.OrbitGenerators
import Quasigroup.GroupReply

/-! Intersect a generated subgroup with a small-index subgroup or
one of its cosets. Only membership in the latter is tested. -/
set_option autoImplicit false
namespace QIso.Schreier
open Short Glue
universe u v
variable {G : Type u} [Group G]
  {S T : List G} {K : Subgroup G} {test : G → Bool}

def intersection (test : G → Bool) (S : List G) (b : ℕ) :=
  raw test S (tour test S b)

def cutCoset (test : G → Bool) (S : List G) (b : ℕ) (a : G) : Reply G :=
  let T := tour test S b
  match T.find? (fun x => test (a⁻¹*x)) with
  | none => .no
  | some x => .yes x {g | g ∈ raw test S T}

variable (ok : ∀ g, test g = true ↔ g ∈ K)
    (h : Frame S K T) (done : next test S T = none)
include ok h done

theorem raw_inside : groupOf (raw test S T) ≤ groupOf S := by
  apply (Subgroup.closure_le _).mpr
  rintro g hg
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hg
  obtain ⟨s,hs,t,ht,e⟩ := (edge _).mp hx
  have m := h.inside _ (pick_mem ok done hx).1
  exact (groupOf S).mul_mem ((groupOf S).inv_mem m)
    (e ▸ (groupOf S).mul_mem (letters_mem hs) (h.inside _ ht))

theorem cut : groupOf (raw test S T) = groupOf S ⊓ K := by
  apply le_antisymm (le_inf (raw_inside ok h done) (raw_le ok done))
  intro x hx
  obtain ⟨t,ht,hk⟩ := factor ok h done hx.1
  have r : 1⁻¹*t ∈ K := by
    rw [inv_one,one_mul]
    simpa only [mul_inv_rev,inv_inv,mul_inv_cancel_left] using K.mul_mem hx.2
      (K.inv_mem (raw_le ok done hk))
  rw [h.same ht h.one r,inv_one,one_mul] at hk
  exact hk

omit h done
variable {b : ℕ} (limit : Small (groupOf S) K b)
include limit

theorem intersection_result : groupOf (intersection test S b) = groupOf S ⊓ K :=
  cut ok (closed ok limit).1 (closed ok limit).2

theorem intersection_size : (intersection test S b).length ≤ 2*S.length*b := by
  have c := (closed ok limit).1
  rw [intersection,raw_count]
  exact Nat.mul_le_mul_left _ (limit _ c.inside c.unique)

theorem cut_correct (a : G) :
    (cutCoset test S b a).Correct (fun x => x ∈ groupOf S ∧ x ∈ coset a K) := by
  obtain ⟨f,d⟩ := closed ok limit
  simp only [cutCoset]
  split
  · rename_i missed
    apply Reply.rejected.mpr
    rintro ⟨x,hx,k⟩
    obtain ⟨t,ht,htx⟩ := factor ok f d hx
    have key : a⁻¹*t ∈ K := by
      simpa only [mul_inv_rev,inv_inv,mul_assoc,mul_inv_cancel_left] using
        K.mul_mem (show a⁻¹*x ∈ K from k) (K.inv_mem (raw_le ok d htx))
    exact List.find?_eq_none.mp missed t ht ((ok _).mpr key)
  rename_i y hy
  have inside := f.inside y (List.mem_of_find?_eq_some hy)
  have testy := List.find?_some hy
  have k : a⁻¹*y ∈ K := (ok _).mp testy
  intro x
  change (x ∈ groupOf S ∧ a⁻¹*x ∈ K) ↔ y⁻¹*x ∈ groupOf (raw test S (tour test S b))
  rw [cut ok f d]
  constructor
  · rintro ⟨h1,h2⟩
    refine ⟨(groupOf S).mul_mem ((groupOf S).inv_mem inside) h1,?_⟩
    simpa only [mul_inv_rev,inv_inv,mul_assoc,mul_inv_cancel_left] using K.mul_mem (K.inv_mem k) h2
  rintro ⟨h1,h2⟩
  exact ⟨by simpa only [mul_inv_cancel_left] using (groupOf S).mul_mem inside h1,
    by simpa only [mul_assoc,mul_inv_cancel_left] using K.mul_mem k h2⟩

end QIso.Schreier
