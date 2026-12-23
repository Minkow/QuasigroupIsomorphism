import Quasigroup.IsolationPerfect
import Quasigroup.IsolationKernel
import Quasigroup.IsolationNatural

/-! Simultaneous restriction and the kernel of the joint projection. Pairwise coprime exponents allow the same proof for any number of projections. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Isolation
open Subgroup Separation Cross
universe u v w z
variable {G : Type u} [Group G] {W : Type u} [Group W] {π : G →* W}
    {H U : Subgroup G} {p l a b : ℕ}
variable {I : Type v} {C : I → Type u} [∀ i, Group (C i)]
    (B : ∀ i, Projection G (C i)) {r : I → ℕ} {i j : I}

structure Result (B : ∀ i, Projection G (C i)) [Fintype I] : Prop where
  cost : (joint B).index ≤ ∏ i, (B i).cut.index
  onto : Function.Surjective (combined B)
  solvable : IsSolvable (combined B).ker
  factors : ∀ H : ∀ i, Subgroup (B i).cut, (∀ i, Perfect (H i)) →
    Subgroup.pi Set.univ H ≤ (views B).range

variable [Fintype I] [Finite G]

theorem restrict (ind : Independent B r a) (start : IsSolvable (original B))
    (pieces : ∀ i, IsSolvable (B i).q.ker) : Result B :=
  ⟨index B,ind.onto,soluble B start pieces,ind.simultaneous pieces⟩

omit [Finite G] in
theorem Result.individual {B : ∀ i, Projection G (C i)} (t : Result B)
    {D : I → Type w} [∀ i, Group (D i)]
    (f : ∀ i, D i →* (B i).cut) (p : ∀ i, Perfect (⊤ : Subgroup (D i)))
    (x : ∀ i, D i) : ∃ g : joint B, ∀ i, (B i).view g.val = (f i (x i)).val := by
  have h := t.factors (fun i => (⊤ : Subgroup (D i)).map (f i)) (fun i => (p i).image _)
  have m : (fun i => f i (x i)) ∈ (views B).range :=
    h (fun i _ => ⟨x i,Subgroup.mem_top _,rfl⟩)
  obtain ⟨g,e⟩ := m
  exact ⟨g,fun i => congrArg Subtype.val (congrFun e i)⟩

end QIso.Isolation

