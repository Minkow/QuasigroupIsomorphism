import Quasigroup.BatchProbeTop

/-! A smaller coordinate group never increases row volume. For translated restrictions and for the fine child, the same initial probes may be reused after changing the input element. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.BatchProbe
open Glue Glue.Active Glue.Family Finset
universe u
variable {α O : Type u} [Fintype α] [Group O] {P : Table α} {V : Family P}
    {a k n : ℕ} {b : V.Names → ℝ} {C : Call V a b O}
set_option maxHeartbeats 2900000
set_option synthInstance.maxSize 15200
variable {X : Type u} {M : ℕ} (s : C.Split) (j : V.Strip a)
variable (p : Plan C X M)

theorem shrink {U W : V.Names → Type u}
    (f : ∀ i, U i → W i) (inj : ∀ i, Function.Injective (f i))
    [∀ i, Finite (W i)] :
    Nat.card (Tuple U j.val) ≤ Nat.card (Tuple W j.val) := by
  apply Nat.card_le_card_of_injective (fun x i => f i.val (x i))
  intro x y h
  exact funext fun i => inj _ (congrFun h i)

def restrict (u : C.BasePass) : Plan u.next X M where
  check := p.check
  keys h := p.keys (u.s.r*h.val)
  valid _ _ := p.valid _ _
  limit _ _ := p.limit _ _

def unary (u : C.UnaryPass) : Plan u.next X M where
  check := p.check
  keys h := p.keys (u.s.r*h.val)
  valid _ _ := p.valid _ _
  limit _ j :=
    (Nat.mul_le_mul_left _ (shrink j (fun i => (C.A.unary i).subtype)
      (fun _ => Subtype.val_injective))).trans (p.limit _ _)

def bottom (r : C.H) (ok : s.top.ok (s.q r)) : Plan (s.bottom r ok) X M where
  check := p.check
  keys h := p.keys (r*h.val)
  valid _ _ := p.valid _ _
  limit _ j :=
    (Nat.mul_le_mul_left _ (shrink j (fun i => (layer C.K i).subtype)
      (fun _ => Subtype.val_injective))).trans (p.limit _ _)

end QIso.BatchProbe

