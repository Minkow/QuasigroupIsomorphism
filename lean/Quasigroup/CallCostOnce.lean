import Quasigroup.CallCostRecord

/-! Append no charge after a failed prefix. Otherwise append precisely the amount returned for the current coset. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.CallCost
open Gluing Gluing.Calls Short Glue Schreier Tensor
universe u v w
variable {G : Type u} [Group G] [Finite G] {M : Type v} [AddCommGroup M]
    [DistribMulAction G M] {A B : G → Prop} {n b c : ℕ}
set_option maxHeartbeats 1400000

abbrev At (A B : G → Prop) (b : ℕ) :=
  ∀ (u : G) (S : List G), (∀ g, A g ↔ u⁻¹*g ∈ groupOf S) →
    Output (fun x : groupOf S => B (u*x.val)) × Fin (b+1)

def bill (d : Result A n) (f : At A B b) : List ℕ := by
  match e : d.state with
  | none => exact []
  | some (u,S) =>
    have h (g : G) : A g ↔ u⁻¹*g ∈ groupOf S := by
      have a := d.correct g
      rw [e] at a
      exact a
    exact [(f u S h).2.val]

theorem one (d : Result A n) (f : At A B b) :
    d.calls + (bill d f).length = (d.once (B := B) (fun u S h => (f u S h).1)).calls ∧
    ∀ z ∈ bill d f, z ≤ b := by
  rcases d with ⟨_|⟨u,S⟩,ok,sz,t,l,full⟩
  · exact ⟨rfl,by simp [bill]⟩
  refine ⟨rfl,?_⟩
  simp only [bill,List.mem_singleton]
  rintro z rfl
  exact Nat.le_of_lt_succ (Fin.isLt _)

def Record.once (r : Record A n b) (f : At A B b) :
    Record (fun g => A g ∧ B g) (n+1) b where
  result := r.result.once fun u S h => (f u S h).1
  charges := r.charges ++ bill r.result f
  length := by rw [List.length_append,r.length]; exact (one _ _).1
  each := by
    intro z m
    exact (List.mem_append.mp m).elim (r.each z) ((one _ _).2 z)

end QIso.CallCost

