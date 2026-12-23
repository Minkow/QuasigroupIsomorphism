import Quasigroup.SearchChosen

/-! The two branch tests use only equality in the image and the
stored lists. Membership in a free subgroup uses an enumeration of size at most N. -/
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

def memberOf (T : List J) (N : ℕ) (g : G) :=
  (tour (fun x => s.equal (s.proj x) 1) T N).any fun x => s.equal (s.proj x) g

theorem memberOf_iff [Finite G] (size : Nat.card (s.image T) ≤ N) (g : G) :
    s.memberOf T N g = true ↔ g ∈ s.image T := by
  let f := fun x => s.equal (s.proj x) 1
  have h : ∀ x, f x = true ↔ x ∈ s.proj.ker := fun _ => s.eq_iff _ _
  simpa only [memberOf,List.any_eq_true,s.eq_iff,f] using
    (enumerates s.proj h size (q := g)).symm

def abelianTest (T : List J) :=
  T.all fun x => T.all fun y => s.same x y

theorem abelianTest_iff (T : List J) :
    s.abelianTest T = true ↔ s.image T ≤ cent (s.image T) := by
  rw [s.under]
  simp only [abelianTest,List.all_eq_true,same,s.eq_iff,s.centers]

theorem dark_le {test : G → Bool} (ok : ∀ g, test g = true ↔ g ∈ Z) (T : List J) :
    s.dark test T = true ↔ s.image T ≤ Z := by
  rw [dark,List.all_eq_true,s.under]
  exact forall_congr' fun _ => forall_congr' fun _ => ok _

end Source

end QIso.Soluble.Search
