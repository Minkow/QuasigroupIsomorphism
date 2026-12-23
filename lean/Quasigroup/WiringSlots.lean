import Quasigroup.WiringEquivalence

/-! Each occurrence has precisely the action of its named coordinate. Transfer the prime field, size bounds and absence of an exit through this identity. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Wiring
open Plot Palette Finset Carry Glue
universe u v w z t
variable {I : Type v} (A : I → Axis.{u}) {Z : Type w} {J : Type z}
  {d T W a n : ℕ} {η ζ : ℝ}

open Panel Concentration

def Bound (A : I → Axis.{u}) (W d n : ℕ) (η : ℝ) :=
  ∀ i, (A i).p ≤ 2^W ∧ (A i).p ∣ n ∧
    (2:ℝ)^(20*η*d) ≤ Nat.card (A i).V ∧ Nat.card (A i).V ≤ 2^d

def ExitAt (A : I → Axis.{u}) (d : ℕ) (η ζ : ℝ) (R : Changes A → Prop) :=
  ∃ i : I, Exit (A i).p d η ζ (fun a => ∃ g, R g ∧ a = g i)

def names (i : I) : Panel.Slot.{u,_} (Changes A) :=
  ⟨block (A i),block (A i),fun g => g i⟩

theorem named (l : List I) (i : Focus (ordered A l)) :
    ∃ j : I, slot (Move.refl (ordered A l)) (perm A l) i = names A j := by
  induction l with
  | nil => cases i
  | cons j l ih =>
    cases i with
    | here => exact ⟨j,rfl⟩
    | next i =>
      obtain ⟨k,h⟩ := ih i
      refine ⟨k,?_⟩
      have e : perm A (j::l) = fun g =>
          Move.cons (B := block (A j)) (C := block (A j)) (g j) (perm A l g) := rfl
      rw [e]
      exact (Panel.next (Move.refl (ordered A l)) (perm A l)
        (B := block (A j)) (C := block (A j)) (AddEquiv.refl _) (fun g => g j) i).trans h

def Equipped (R : Changes A → Prop) (W d n : ℕ) (η ζ : ℝ) (M : Panel.Slot.{u,_} (Changes A)) :=
  ∃ (q : ℕ) (_ : Fact q.Prime) (_ : Module (ZMod q) M.src.V) (_ : Module (ZMod q) M.dst.V),
    q ≤ 2^W ∧ q ∣ n ∧
    ((2:ℝ)^(20*η*d) ≤ Fintype.card M.src.V ∧ Fintype.card M.src.V ≤ 2^d) ∧
    ¬ Exit q d η ζ (fun a => ∃ g, R g ∧ a = M.action g)

variable [Fintype I]

theorem equipment (R : Changes A → Prop) (size : Bound A W d n η)
    (quiet : ¬ ExitAt A d η ζ R) :
    ∀ i : Focus (layout A), Equipped A R W d n η ζ (slot 1 (map A) i) := by
  intro i
  obtain ⟨j,h⟩ := named A _ i
  change Equipped A R W d n η ζ (slot (Move.refl _) (perm A _) i)
  rw [h]
  obtain ⟨p,l,v,b⟩ := size j
  refine ⟨(A j).p,inferInstance,(inferInstanceAs (Module (ZMod (A j).p) (A j).V)),
    (inferInstanceAs (Module (ZMod (A j).p) (A j).V)),p,l,?_,fun u => quiet ⟨j,u⟩⟩
  rw [← Nat.card_eq_fintype_card]
  exact ⟨v,b⟩

end QIso.Wiring

