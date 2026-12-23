import Quasigroup.SmallIntersection
import Quasigroup.CosetQuery

/-! A target test that is a coset on the generated group suffices.
Its ambient homogeneous subgroup need not lie in that group. -/
set_option autoImplicit false
namespace QIso.Schreier
open Short Glue
universe u
variable {G : Type u} [Group G] (S : List G) (test target : G → Bool) (b : ℕ)

def findState : State G :=
  let T := tour test S b
  (T.find? target).map (fun r => (r,raw test S T))

theorem findState_correct {K : Subgroup G} {P : G → Prop}
    (ok : ∀ g, test g = true ↔ g ∈ K)
    (compare : ∀ g ∈ groupOf S, target g = true ↔ P g)
    (cosets : ∀ r ∈ groupOf S, P r → ∀ g ∈ groupOf S, P g ↔ r⁻¹*g ∈ K)
    (small : Small (groupOf S) K b) :
    (reply (findState S test target b)).Correct (fun g => g ∈ groupOf S ∧ P g) := by
  obtain ⟨f,d⟩ := closed ok small
  unfold findState
  dsimp only
  cases e : (tour test S b).find? target with
  | none =>
    apply Reply.rejected.mpr
    rintro ⟨g,hg,h⟩
    obtain ⟨a,ha,c⟩ := factor ok f d hg
    refine List.find?_eq_none.mp e a ha ((compare _ (f.inside a ha)).mpr ?_)
    apply (cosets g hg h a (f.inside a ha)).mpr
    simpa only [mul_inv_rev,inv_inv] using K.inv_mem (raw_le ok d c)
  | some r =>
    have hr := f.inside r (List.mem_of_find?_eq_some e)
    have p := (compare r hr).mp (List.find?_some e)
    intro g
    change (g ∈ groupOf S ∧ P g) ↔ r⁻¹*g ∈ groupOf (raw test S (tour test S b))
    rw [cut ok f d]
    constructor
    · rintro ⟨m,h⟩
      exact ⟨(groupOf S).mul_mem ((groupOf S).inv_mem hr) m,(cosets r hr p g m).mp h⟩
    rintro ⟨m,h⟩
    have hg : g ∈ groupOf S := by
      simpa only [mul_inv_cancel_left] using (groupOf S).mul_mem hr m
    exact ⟨hg,(cosets r hr p g hg).mpr h⟩

end QIso.Schreier
