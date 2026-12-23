import Quasigroup.SolubleTheorem
import Quasigroup.RecordProcedures

/-! Explicit transport of colors. A subgroup fixing a single position
either preserves every solution at that position or has no solution
in the current coset. -/
set_option autoImplicit false
namespace QIso.Soluble
open Short Schreier Finset
universe u v w
variable {G : Type u} [Group G] {X : Type v} [MulAction G X]
open Glue Factors
variable [DecidableEq X] {S : List G} {U : List X} {C : Type w} [DecidableEq C]
    {β : ℕ} {member : G → List G → Bool}

def colorAtom (c d : X → C) (r : G) (S : List G) (x : X) : State G :=
  if c x = d (r • x) then some (r,S) else none

omit [DecidableEq X] in
theorem color_single (c d : X → C) :
    Single (fun x (g : G) => c x = d (g • x)) (colorAtom c d) := by
  intro r S x fix g
  have eq (m : g ∈ coset r (groupOf S)) : g • x = r • x := by
    obtain ⟨h,hg,rfl⟩ := mem_coset.mp m
    rw [mul_smul,fix _ hg]
  unfold colorAtom
  split
  · rename_i ok
    exact ⟨fun t => t.1,fun m => ⟨m,ok.trans (congrArg d (eq m)).symm⟩⟩
  rename_i bad
  exact ⟨fun t => (bad ((congrArg d (eq t.1)) ▸ t.2)).elim,fun n => False.elim n⟩

def colorTransport (member : G → List G → Bool)
    (S : List G) (U : List X) (c d : X → C) : State G :=
  (execute (colorAtom c d) member 1 S U).state

theorem invariant (h : Records.Stable S U) : Invariant S U.toFinset :=
  fun _ m _ n => List.mem_toFinset.mpr (h _ m _ (List.mem_toFinset.mp n))

omit [DecidableEq X] in
theorem soluble_image [IsSolvable (MulAction.toPermHom G X).range] (S : List G) :
    SolubleOn S X :=
  solvable_of_solvable_injective (Subgroup.inclusion_injective
    (Subgroup.map_le_range (MulAction.toPermHom G X) (groupOf S)))

variable (ok : ∀ g s, member g s = true ↔ g ∈ groupOf s)
include ok

theorem colors_correct (inv : Records.Stable S U) (c d : X → Bool) :
    (reply (colorTransport member S U c d)).Correct (Records.Color S U c d) := by
  intro g
  have p := correct (colorAtom c d) ok (colors_local c d)
    (color_single c d) 1 (invariant inv)
  refine Iff.trans ?_ (p g)
  change (_ ∧ _) ↔ (1:G)⁻¹*g ∈ groupOf S ∧ _
  rw [inv_one,one_mul]
  rfl

end QIso.Soluble
