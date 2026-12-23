import Quasigroup.SiftSound

/-! It suffices to test letters times entries, including the identity
entry. These tests restrict to every level. No assumption is needed
that different entries have different images at the first level. -/
set_option autoImplicit false
namespace QIso.Sims
open Short Schreier
universe u v w
variable {G : Type u} [Group G] {X : Type v} [MulAction G X] [DecidableEq X]
    {S T : List G} {H : Subgroup G} {U : List X} {x : X} {g r : G}

def Closed (U : List X) (T : List G) :=
  ∀ a ∈ letters T, ∀ t ∈ (1:G)::T, sift U T (a*t) = none

theorem id_passes (U : List X) (T : List G) : sift U T 1 = none := by
  induction U generalizing T with
  | nil => rfl
  | cons x U ih => rw [fixed (one_smul G x),ih]

theorem lower_entry (m : g ∈ (1:G)::below x T) : g ∈ (1:G)::T ∧ g • x = x := by
  rcases List.mem_cons.mp m with rfl|h
  · exact ⟨.head _,one_smul _ _⟩
  exact ⟨.tail _ (below_mem.mp h).1,(below_mem.mp h).2⟩

theorem lower_letter (m : g ∈ letters (below x T)) : g ∈ letters T ∧ g • x = x := by
  rcases List.mem_append.mp m with h|h
  · exact ⟨List.mem_append_left _ (below_mem.mp h).1,(below_mem.mp h).2⟩
  obtain ⟨a,mem,rfl⟩ := List.mem_map.mp h
  obtain ⟨ma,fix⟩ := below_mem.mp mem
  exact ⟨List.mem_append_right _ (List.mem_map.mpr ⟨_,ma,rfl⟩),by rw [inv_smul_eq_iff,fix]⟩

theorem Closed.drop (cl : Closed (x::U) T) : Closed U (below x T) := by
  intro a m t n
  obtain ⟨s,f⟩ := lower_letter m
  obtain ⟨r,k⟩ := lower_entry n
  have w : (a*t) • x = x := by rw [mul_smul,k,f]
  exact (fixed w).symm.trans (cl a s t r)

def Full (U : List X) (T : List G) := ∀ g ∈ groupOf T, sift U T g = none

theorem passed_product (base : Base H (x::U)) (le : groupOf T ≤ H)
    (full : Full U (below x T)) (m : g ∈ H) (pass : sift (x::U) T g = none)
    (k : r ∈ groupOf (below x T)) : sift (x::U) T (g*r) = none := by
  have fr : r • x = x := (below_group le k).2
  have same : lookup x T (g*r) = lookup x T g := by simp only [lookup,mul_smul,fr]
  rw [sift,same]
  rw [sift] at pass
  cases h : lookup x T g with
  | none => simp [h] at pass
  | some t =>
    rw [h] at pass
    have b := sound base.drop (below_group le) (residual le m h) pass
    exact full _ (by rw [←mul_assoc]; exact (groupOf _).mul_mem b k)

end QIso.Sims
