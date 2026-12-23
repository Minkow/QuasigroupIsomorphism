import Quasigroup.CyclicFieldModel
import Quasigroup.FlagScanCache

/-! Extend a partially known table by a single orbit and subtraction step. Search first for a predecessor under a generator, then for a difference of two known rows. -/
set_option autoImplicit false
namespace QIso.FormScan
open CyclicScan Short Module FlagScan Schreier
universe u v w
variable {G : Type u} [Group G] {V : Type v} [AddCommGroup V] [DistribMulAction G V]
    [DecidableEq V] (S : List G)
set_option maxHeartbeats 620000

abbrev Table (V : Type v) := V → V → V

def next (A : Deck V) (T : Finset V) (R : Table V) (x : V) : V → V :=
  if x ∈ T then R x else
    match (letters S).find? (fun g => decide (g⁻¹ • x ∈ T)) with
    | some g => fun y => R (g⁻¹ • x) (g⁻¹ • y)
    | none =>
      let z := (A.entries.find? (fun a => decide (a ∈ T ∧ a-x ∈ T))).getD 0
      fun y => R z y - R (z-x) y

variable {B : Table V} (fix : ∀ (g : G) x y, B (g • x) (g • y) = B x y)
    (diff : ∀ x z y, B (x-z) y = B x y - B z y)
include fix diff

theorem next_eq (A : Deck V) (T : Finset V) (R : Table V)
    (h : ∀ z ∈ T, R z = B z) (x : V) (t : x ∈ expand S T) :
    next S A T R x = B x := by
  rw [next]
  split
  · exact h x (by assumption)
  rename_i nx
  cases e : (letters S).find? (fun g => decide (g⁻¹ • x ∈ T)) with
  | some g =>
    have u : g⁻¹ • x ∈ T := by simpa only [decide_eq_true_eq] using List.find?_some e
    funext y
    exact (congrFun (h _ u) (g⁻¹ • y)).trans (fix g⁻¹ x y)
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
    funext y
    rw [←diff,sub_sub_cancel]

end QIso.FormScan

