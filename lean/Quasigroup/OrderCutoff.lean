import Quasigroup.OrbitGenerators

/-! Stop enumerating as soon as b+1 cosets have been seen. If the
list has length at most b, the search already certifies exhaustion. -/
set_option autoImplicit false
namespace QIso.Schreier
open Short
universe u v
variable {G : Type u} [Group G]
  {S T : List G} {K : Subgroup G} {test : G → Bool}

theorem grow_end (test : G → Bool) (S T : List G) (n : ℕ) :
    (grow test S n T).length = n+T.length ∨ next test S (grow test S n T) = none := by
  induction n generalizing T with
  | zero => exact .inl (by simp [grow])
  | succ n ih =>
    rw [grow]
    cases e : next test S T with
    | none => exact .inr e
    | some x =>
      simpa only [List.length_cons,Nat.succ_add,Nat.add_succ] using ih (x::T)

theorem grow_bound (test : G → Bool) (S T : List G) (n : ℕ) :
    (grow test S n T).length ≤ n+T.length := by
  induction n generalizing T with
  | zero => simp [grow]
  | succ n ih =>
    rw [grow]
    cases next test S T with
    | none => exact Nat.le_add_left _ _
    | some x =>
      simpa only [List.length_cons,Nat.succ_add,Nat.add_succ] using ih (x::T)

variable (ok : ∀ g, test g = true ↔ g ∈ K)
include ok

theorem prefix_preserved (f : Frame S K T) (n : ℕ) : Frame S K (grow test S n T) := by
  induction n generalizing T with
  | zero => exact f
  | succ n ih =>
    rw [grow]
    cases e : next test S T with
    | none => exact f
    | some x => exact ih (append ok f e)

theorem prefix_frame (S : List G) (b : ℕ) : Frame S K (tour test S b) :=
  prefix_preserved ok (T := [1]) ⟨by simp,by simp,by simp⟩ b

omit ok
variable {A : Type v} [Group A] (ρ : G →* A) (kernel : ∀ g, test g = true ↔ g ∈ ρ.ker)
    (gen : groupOf S = ⊤)
include kernel gen

theorem cutoff [Finite G] (b : ℕ) :
    (tour test S b).length ≤ b ↔ Nat.card ρ.range ≤ b := by
  have f := prefix_frame kernel S b
  constructor
  · intro short
    have done : next test S (tour test S b) = none := by
      rcases grow_end test S [1] b with h | h
      · change (tour test S b).length = b+1 at h
        omega
      exact h
    have onto : Function.Surjective (fun i : Fin (tour test S b).length =>
        ρ.rangeRestrict ((tour test S b).get i)) := by
      rintro ⟨_,g,rfl⟩
      obtain ⟨t,ht,k⟩ := factor kernel f done (show g ∈ groupOf S from gen.symm ▸ Subgroup.mem_top _)
      obtain ⟨i,rfl⟩ := List.mem_iff_get.mp ht
      have m := MonoidHom.mem_ker.mp (raw_le kernel done k)
      rw [map_mul,map_inv,inv_mul_eq_one] at m
      exact ⟨i,Subtype.ext m⟩
    exact (Nat.card_le_card_of_surjective _ onto).trans ((Nat.card_fin _).le.trans short)
  intro size
  letI : Finite ρ.range :=
    Finite.of_surjective _ (MonoidHom.rangeRestrict_surjective ρ)
  have lim : Small (groupOf S) ρ.ker b := by
    refine by_values ρ.rangeRestrict size ?_
    intro x _ y _ h
    rw [MonoidHom.mem_ker,map_mul,map_inv,show ρ x = ρ y from congrArg Subtype.val h,inv_mul_cancel]
  exact lim _ f.inside f.unique

end QIso.Schreier
