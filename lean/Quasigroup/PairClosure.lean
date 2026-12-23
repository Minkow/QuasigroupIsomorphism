import Quasigroup.InvariantPairs

/-! The actual closure under the local rules is the least
invariant equivalence containing the initial pairs. -/
set_option autoImplicit false
namespace QIso.Soluble
open Short Schreier Finset
universe u v w
variable {G : Type u} [Group G] {X : Type v} [MulAction G X]
variable [DecidableEq X] {S : List G} {D : Finset X} {R : Finset (X × X)}

theorem fixed_part (inv : Invariant S D) (closed : expand S D R = R) :
    Partition S D R := by
  have sub : R ⊆ D ×ˢ D := closed ▸ filter_subset _ _
  have put (x y : X) := (expands S D R x y).mpr
  rw [closed] at put
  have step (g : G) (hg : g ∈ letters S) {x y : X} (m : (x,y) ∈ R) :
      (g • x,g • y) ∈ R := by
    obtain ⟨a,b⟩ := mem_product.mp (sub m)
    exact put _ _ ⟨⟨inv _ (letters_mem hg) _ a,inv _ (letters_mem hg) _ b⟩,
      .inr (.inr (.inr (.inr ⟨g,hg,by simpa only [inv_smul_smul]⟩)))⟩
  refine ⟨sub,fun x h => put x x ⟨⟨h,h⟩,.inr (.inl rfl)⟩,?_,?_,?_⟩
  · intro x y m
    exact put y x ⟨(mem_product.mp (sub m)).symm,.inr (.inr (.inl m))⟩
  · intro x y z a b
    obtain ⟨hx,hy⟩ := mem_product.mp (sub a)
    exact put x z ⟨⟨hx,(mem_product.mp (sub b)).2⟩,
      .inr (.inr (.inr (.inl ⟨y,hy,a,b⟩)))⟩
  intro g hg x y m
  induction hg using Subgroup.closure_induction_left with
  | one => simpa only [one_smul]
  | mul_left a ha _ _ ih =>
    rw [mul_smul,mul_smul]
    exact step a (List.mem_append_left _ ha) ih
  | inv_mul_cancel a ha _ _ ih =>
    rw [mul_smul,mul_smul]
    exact step a⁻¹ (List.mem_append_right _ (List.mem_map.mpr ⟨_,ha,rfl⟩)) ih

def saturate (S : List G) (D : Finset X) (R : Finset (X × X)) :=
  growSet (fun a => expand S D a) (D ×ˢ D).card R

theorem saturate_part (inv : Invariant S D) (sub : R ⊆ D ×ˢ D) :
    Partition S D (saturate S D R) := by
  apply fixed_part inv
  exact (stable_growth (fun a => expand S D a) (fun a => a ⊆ D ×ˢ D)
    (fun _ h => h) (fun a => includes S D a) (fun _ _ => filter_subset _ _) sub _ (Nat.le_add_left _ _)).2

theorem sat_contains (S : List G) (sub : R ⊆ D ×ˢ D) : R ⊆ saturate S D R := by
  exact (growth_invariant (fun a => expand S D a) (fun a => R ⊆ a ∧ a ⊆ D ×ˢ D)
    (fun a h => ⟨Subset.trans h.1 (includes S D a h.2),filter_subset _ _⟩)
    (show R ⊆ R ∧ R ⊆ D ×ˢ D from ⟨Subset.rfl,sub⟩) _).1

theorem least_part {W : Finset (X × X)} (part : Partition S D W) (h : R ⊆ W) :
    saturate S D R ⊆ W :=
  growth_invariant (fun a => expand S D a) (fun a => a ⊆ W) (fun a => stays S D a part) h _

end QIso.Soluble
