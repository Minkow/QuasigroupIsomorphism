import Quasigroup.WiringSlots

/-! Equivariance of the table indexed by an ordered list and exact transfer of slot exits through the dependent labels. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Wiring
open Plot Palette Finset Carry Glue
universe u v w z t
variable {I : Type v} (A : I → Axis.{u}) {Z : Type w} {J : Type z}
  {d T W a n : ℕ} {η ζ : ℝ}
variable [Fintype I] (H : Finset J) (F : Tuple A → Z) (g : J → Tuple A → Z)

def table (f : Tuple A → Z) := f ∘ (cells A).symm

def transport (e : Changes A) (y : Tuple A → Z) := ∀ x, y (act A e x) = F x

def genuine (e : Changes A) := ∃ j ∈ H, transport A F e (g j)

theorem ordered_ok (e : Changes A) (y : Tuple A → Z) :
    (∀ z, table A y ((map A e).act z) = table A F z) ↔ transport A F e y := by
  rw [(cells A).surjective.forall]
  simp only [relates,table,Function.comp_apply,Equiv.symm_apply_apply,transport]

theorem permitted (e : Changes A) :
    Panel.allowed H (table A F) (table A ∘ g) (map A e) ↔ genuine A H F g e := by
  simp only [Panel.allowed,genuine,Function.comp_apply,ordered_ok]

open Panel (slot)

theorem prepare (size : Bound A W d n η) (quiet : ¬ ExitAt A d η ζ (genuine A H F g)) :
    ∃ (p : Focus (layout A) → ℕ) (_ : ∀ i, Fact (Nat.Prime (p i)))
      (_ : ∀ i, Module (ZMod (p i)) i.axis.V)
      (_ : ∀ i, Module (ZMod (p i)) (i.send (1 : Move (layout A) (layout A))).axis.V),
      (∀ i, p i ≤ 2^W) ∧ (∀ i, p i ∣ n) ∧
      (∀ i : Focus (layout A), (2:ℝ)^(20*η*d) ≤ Fintype.card i.axis.V ∧ Fintype.card i.axis.V ≤ 2^d) ∧
      ¬ Panel.Signal H (table A F) (table A ∘ g) 1 p d η ζ := by
  have w := equipment A _ size quiet
  unfold Equipped at w
  choose p pr src dst ok using w
  refine ⟨p,pr,src,dst,fun i => (ok i).1,fun i => (ok i).2.1,fun i => (ok i).2.2.1,?_⟩
  rintro ⟨i,b⟩
  apply (ok i).2.2.2
  letI : Fact (p i).Prime := pr i
  letI : Module (ZMod (p i)) i.axis.V := src i
  letI : Module (ZMod (p i)) (i.send (1 : Move (layout A) (layout A))).axis.V := dst i
  apply b.restrict
  rintro _ ⟨e,he,rfl⟩
  exact ⟨_,(permitted A H F g e).mpr he,rfl⟩

end QIso.Wiring

