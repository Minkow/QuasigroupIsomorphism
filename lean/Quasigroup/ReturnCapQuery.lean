import Quasigroup.ShiftRepair

/-! A coordinate query can be capped by a finite key determining that coordinate. The entire codomain may be infinite. -/
set_option autoImplicit false
namespace QIso.ReturnCap
open Shifts Short Schreier Glue Gluing
universe u v w t r l
variable {G : Type u} [Group G] {I : Type v} {R : Type w} [AddCommGroup R]
    {X : Type r} [Finite X] {b : ℕ}
set_option maxHeartbeats 720000

def Reads (X : Type r) (τ : G → I → R) :=
  ∀ i, ∃ key : G → X, ∀ g h, key g = key h → τ g i = τ h i

variable [DecidableEq R] {τ : G → I → R} (law : ∀ a c, τ (a*c) = τ a + τ c)
    (seen : Reads X τ) (bound : Nat.card X ≤ b)
include law seen bound

theorem link (i : I) (z : I → R) :
    Link (initial ⊤) (Equations.goal τ law (AddMonoidHom.id _) i z)
      (Equations.query τ (AddMonoidHom.id _) i z b) := by
  refine ⟨fun _ _ => Subgroup.mem_top _,le_top,fun _ => decide_eq_true_iff,
    fun _ => decide_eq_true_iff,?_⟩
  obtain ⟨k,h⟩ := seen i
  exact by_values k bound (fun x _ y _ e =>
    (Equations.same τ law (AddMonoidHom.id _) i y x).mpr (h _ _ e))

def check (i : I) (z : I → R) :
    Schreier.Filter (fun g => τ g i = z i) where
  tests := [Equations.query τ (AddMonoidHom.id _) i z b]
  works := fun valid s g => (link law seen bound i z).restricted valid s
    (fun _ _ => Subgroup.mem_top _) g

theorem compute (L : List I) (all : ∀ i, i ∈ L) {member : G → List G → Bool}
    (ok : ∀ g S, member g S = true ↔ g ∈ groupOf S)
    {S : List G} (gen : groupOf S = ⊤) (z : I → R) :
    (reply (Equations.compute τ (AddMonoidHom.id _) L b member S z)).Correct
      (fun g => τ g = z) := by
  let d := Schreier.Filter.compile (fun i => check law seen bound i z) L all
  have eq : d.tests = Equations.queries τ (AddMonoidHom.id _) L b z := by
    change L.flatMap (fun i => [Equations.query τ (AddMonoidHom.id _) i z b]) = _
    unfold Equations.queries
    have q {Y : Type v} {T : Type u} (f : Y → T) (W : List Y) :
        W.flatMap (fun i => [f i]) = W.map f := by
      induction W with
      | nil => rfl
      | cons i W ih => simp [ih]
    exact q (fun i => Equations.query τ (AddMonoidHom.id _) i z b) L
  have h := d.answer ok ((Short.generates ok S).trans gen)
  rw [eq] at h
  exact fun g => funext_iff.trans (h g)

end QIso.ReturnCap

