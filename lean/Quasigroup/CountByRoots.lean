import Quasigroup.TerminalCharge

/-! A root set for counting can be longer than the arity limit.
Only pairs of inputs are used while propagating agreement. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Glue.Family
open Finset Active
universe u v w t r
variable {α : Type u} [Fintype α] {P : Table α} {V : Family P} {a h : ℕ}
    {K : V.Names → Type v} [∀ i, Group (K i)]
    {M : V.Names → Type w} [∀ i, Group (M i)]

open Factors
variable {A : V.Groups a K} [Subsingleton (K V.zero)]
    (r : Maintains A) (enough : 3 ≤ a) {Z : Finset V.Names} (roots : ∀ i, V.implies Z i)

include r enough roots

theorem determine_all (s t : A.kernel) (same : ∀ i ∈ Z, s.val i = t.val i) : s = t := by
  let stable := {x | s.val (V.label x) = t.val (V.label x)}
  have cl : P.Closed stable := fun {x y} a b => r.operation enough s t .product x y a b
  have seed : V.row Z ⊆ stable := by
    intro x hx
    change s.val (V.label x) = t.val (V.label x)
    rcases in_scope.mp hx with a | b
    · rw [(V.at_zero x).mpr a]
      exact Subsingleton.elim _ _
    exact same _ b
  apply Subtype.ext
  funext i
  obtain ⟨x,rfl⟩ := Quotient.mk_surjective i
  exact P.gen_le cl seed (roots (V.label x) x rfl)

theorem root_inj : Function.Injective ((Active.read K Z).comp A.kernel.subtype) :=
  fun x y e => determine_all r enough roots x y (fun i hi => congrFun e ⟨i,hi⟩)

variable [∀ i, Finite (K i)]

theorem root_order : Nat.card A.kernel ≤ ∏ i ∈ Z, Nat.card (K i) := by
  have h := Nat.card_le_card_of_injective _ (root_inj r enough roots)
  rw [Tuple,Nat.card_pi,← prod_subtype Z (fun _ => Iff.rfl) (fun i => Nat.card (K i))] at h
  exact h

theorem root_bits : bits A.kernel ≤ ∑ i ∈ Z, bits (K i) := by
  unfold bits
  have e := Real.logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) (Nat.cast_pos.mpr Nat.card_pos)
    (Nat.cast_le.mpr (root_order r enough roots))
  rwa [Nat.cast_prod,Real.logb_prod _ _ (fun i _ => (Nat.cast_pos.mpr Nat.card_pos).ne')] at e

end QIso.Glue.Family
