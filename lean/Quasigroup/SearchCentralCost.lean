import Quasigroup.SearchCentral

/-! Small commutator sets bound each conjugacy orbit. Computing a
center only needs the size of the central kernel, even for a large group. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Soluble.Search
open Subgroup Linear Cross
universe u v w r
variable {G : Type u} [Group G] {Q : Type v} [Group Q] {π : G →* Q}
    {B L U X Z : Subgroup G} {A R : Subgroup Q}
    {M : Type w} [AddCommGroup M] {ρ : Rep G M} {N a p b : ℕ}

open Short Schreier
variable {J : Type r} [Group J] {S T V : List J}

namespace Source
variable (s : Source J G b)

variable {n : ℕ}

theorem central_ok (c : s.Cheap T V n) :
    groupOf (s.central n T V) = groupOf T ⊓ (cent (s.image V)).comap s.proj := by
  have h : s.Cheap (select s.member T) V n := by
    unfold Cheap
    rw [Short.generates s.test]
    exact c
  exact (s.cuts h).trans (by rw [Short.generates s.test])

theorem central_image (c : s.Cheap T V n) :
    s.image (s.central n T V) = s.image T ⊓ cent (s.image V) := by
  rw [image,s.central_ok c]
  ext y
  constructor
  · rintro ⟨x,⟨a,d⟩,rfl⟩
    exact ⟨⟨_,a,rfl⟩,d⟩
  rintro ⟨⟨x,a,rfl⟩,d⟩
  exact ⟨_,⟨a,d⟩,rfl⟩

theorem cheap [Finite G] (lim : Nat.card Z ≤ n)
    (inside : ∀ t ∈ s.image T, ∀ x ∈ s.image V, ⁅t,x⁆ ∈ Z) :
    s.Cheap T V n := by
  intro x m
  let key : J → Z := fun t =>
    if h : t ∈ groupOf T then ⟨_,inside (s.proj t) (mem_map_of_mem _ h) _ (s.of_member m)⟩ else 1
  refine by_values key lim ?_
  intro g hg t ht e
  have h : ⁅s.proj g,s.proj x⁆ = ⁅s.proj t,s.proj x⁆ := by
    simpa only [key,dif_pos hg,dif_pos ht] using congrArg Subtype.val e
  rw [fixed,mem_comap,mem_centralizer_singleton_iff,map_mul,map_inv]
  rw [commutatorElement_def,commutatorElement_def] at h
  calc
    _ = (s.proj t)⁻¹ * (s.proj g*s.proj x*(s.proj g)⁻¹*(s.proj x)⁻¹) *
        s.proj x*s.proj g := by group
    _ = _ := by rw [h]; group

theorem normal_cost [Finite G] [(s.image V).Normal] (lim : Nat.card (s.image V) ≤ n) (T : List J) :
    s.Cheap T V n :=
  s.cheap lim fun _ _ _ m => commutator_le_right (⊤ : Subgroup G) _
    (commutator_mem_commutator (Subgroup.mem_top _) m)

end Source

end QIso.Soluble.Search
