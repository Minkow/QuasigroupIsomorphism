import Quasigroup.FormScanStep

/-! A known displacement value extends under the action and differences. For z = x + (z − x), the cross term uses x and z − x in precisely this order. -/
set_option autoImplicit false
namespace QIso.RefineScan
open CyclicScan Short Module FlagScan Schreier
universe u v w
variable {G : Type u} [Group G] {V : Type v} [AddCommGroup V] [DistribMulAction G V]
    [DecidableEq V] (S : List G)
set_option maxHeartbeats 620000

variable (P : V → V → V)

def next (A : Deck V) (T : Finset V) (R : V → V) (x : V) : V :=
  if x ∈ T then R x else
    match (letters S).find? (fun g => decide (g⁻¹ • x ∈ T)) with
    | some g => R (g⁻¹ • x)
    | none =>
      let z := (A.entries.find? (fun a => decide (a ∈ T ∧ a-x ∈ T))).getD 0
      R z - R (z-x) - P x (z-x)

variable {B : V → V} (fix : ∀ (g : G) x, B (g • x) = B x)
    (diff : ∀ x z, B (x+z) = B x + B z + P x z)
include fix diff

theorem next_eq (A : Deck V) (T : Finset V) (R : V → V)
    (h : ∀ z ∈ T, R z = B z) (x : V) (t : x ∈ expand S T) :
    next S P A T R x = B x := by
  rw [next]
  split
  · exact h x (by assumption)
  rename_i nx
  cases e : (letters S).find? (fun g => decide (g⁻¹ • x ∈ T)) with
  | some g =>
    have u : g⁻¹ • x ∈ T := by simpa only [decide_eq_true_eq] using List.find?_some e
    exact (h _ u).trans (fix g⁻¹ x)
  | none =>
    obtain ⟨a,m,v⟩ := ((member S T x).mp t).resolve_left nx
    have hit : ∃ z, A.entries.find? (fun w => decide (w ∈ T ∧ w-x ∈ T)) = some z := by
      rcases v with ⟨b,n,rfl⟩|⟨g,n,rfl⟩
      · exact Option.isSome_iff_exists.mp (List.find?_isSome.mpr
          ⟨a,A.all a,decide_eq_true ⟨m,by rwa [sub_sub_cancel]⟩⟩)
      · have bad := List.find?_eq_none.mp e g n
        simp only [inv_smul_smul,m,decide_true] at bad
        exact (bad trivial).elim
    obtain ⟨z,k⟩ := hit
    have a : z ∈ T ∧ z-x ∈ T := by simpa only [decide_eq_true_eq] using List.find?_some k
    simp only [k,Option.getD_some,h _ a.1,h _ a.2]
    have w := diff x (z-x)
    rw [show x + (z-x) = z by abel] at w
    rw [w]
    abel


end QIso.RefineScan

