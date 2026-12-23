import Quasigroup.Restriction

/-! Pulling the source generators back from a successful restriction.
The rejected case uses only necessity. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Glue.Active
open Subgroup Factors Diagonal Consistency
universe u v w t s r
variable {I : Type u} {K : I → Type v} [∀ i, Group (K i)]
    {J : Type w} {strip : J → Finset I}

variable {G : Type t} [Group G] {H : Type s} [Group H]
    {π : H →* G} {D : Extension K π} {B : Extension.Tests π J} {A : System K strip}

variable {M : I → Type*} [∀ i, Group (M i)] {f : ∀ i, M i →* K i}
namespace Restriction

theorem retain {P : Set H} (closed : Consistency.Closed P)
    (sub : ∀ g, (∀ j, B.ok g j) → g ∈ P)
    (inj : ∀ i, Function.Injective (f i))
    (ker : ∀ g ∈ P, ∀ x, g*D.shift x ∈ P ↔ ∃ y, product f y = x) (ok : P.Nonempty) :
    ∃ s : Restriction D B f, P = coset s.r s.W := by
  obtain ⟨r,hr⟩ := ok
  obtain ⟨W,e⟩ := closed.coset_of_mem hr
  refine ⟨⟨r,W,inj,fun g h => e ▸ sub g h,?_⟩,e⟩
  intro x
  have h := ker r hr x
  rw [e] at h
  change r⁻¹*(r*D.shift x) ∈ W ↔ _ at h
  rwa [inv_mul_cancel_left] at h

variable (s : Restriction D B f)

theorem give_back {x : s.W} {Y : Set s.W}
    (exactChild : ∀ y, (∀ j, s.child.ok y j) ↔ y ∈ coset x (Subgroup.closure Y))
    (g : H) :
    (∀ j, B.ok g j) ↔ g ∈ coset (s.r*x.val) (Subgroup.closure (s.W.subtype '' Y)) := by
  rw [s.solutions,← MonoidHom.map_closure,mem_coset]
  constructor
  · rintro ⟨y,rfl,hy⟩
    obtain ⟨z,hz,rfl⟩ := mem_coset.mp ((exactChild _).mp hy)
    exact ⟨_,Subgroup.mem_map_of_mem _ hz,mul_assoc _ _ _⟩
  rintro ⟨_,⟨z,hz,rfl⟩,rfl⟩
  exact ⟨x*z,(mul_assoc _ _ _).symm,(exactChild _).mpr (mem_coset.mpr ⟨z,hz,rfl⟩)⟩

end Restriction
end QIso.Glue.Active
