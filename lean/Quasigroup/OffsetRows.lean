import Quasigroup.NormalizeRows
import Mathlib.GroupTheory.Coset.Card

/-! At a fixed base, row constraints are translates. The one-slot
intersections and the subsequent row intersections are different
tests, and each can separately be empty. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Glue.Active
open Subgroup
universe u v w a b
variable {I : Type u} {K : I → Type v} {M : I → Type w}
    [∀ i, Group (K i)] [∀ i, Group (M i)]
    {L : Subgroup (∀ i, K i)} {o : I}

theorem difference {G : Type*} [Group G] {H : Subgroup G} {x y b : G}
    (h : x ∈ coset b H) : y ∈ coset b H ↔ x⁻¹*y ∈ H := by
  change b⁻¹*x ∈ H at h
  rw [← H.mul_mem_cancel_left h,← mul_assoc,mul_assoc b⁻¹,mul_inv_cancel,mul_one]
  rfl

namespace System
variable {J : Type a} {strip : J → Finset I} (A : System K strip)

abbrev Offsets (K : I → Type v) (strip : J → Finset I) := ∀ j, Tuple K (strip j)

def accepts (b : Offsets K strip) (x : ∀ i, K i) :=
  ∀ j, read K (strip j) x ∈ coset (b j) (A.rows j)

variable {A} {b : Offsets K strip} {x y : ∀ i, K i}

theorem translates (h : A.accepts b x) : A.accepts b y ↔ y ∈ coset x A.kernel := by
  change _ ↔ x⁻¹*y ∈ A.kernel
  rw [A.member]
  unfold accepts solution
  apply forall_congr'
  intro j
  rw [map_mul,map_inv]
  exact difference (h j)

def admissible (A : System K strip) (b : Offsets K strip) (x : ∀ i, K i) :=
  ∀ i j (h : i ∈ strip j), ∃ w ∈ coset (b j) (A.rows j), w ⟨i,h⟩ = x i

theorem necessary (ok : A.accepts b x) : A.admissible b x :=
  fun _ j _ => ⟨_,ok j,rfl⟩

theorem unary_shift (ok : A.admissible b x) :
    A.admissible b y ↔ ∃ z, y = x * product A.emb z := by
  constructor
  · intro h
    have e (i : I) : (x i)⁻¹ * y i ∈ A.unary i := by
      rw [A.unary_iff]
      intro j k
      obtain ⟨u,d,f⟩ := ok i j k
      obtain ⟨v,g,r⟩ := h i j k
      exact ⟨u⁻¹*v,(difference d).mp g,by simp [f,r]⟩
    exact ⟨fun i => ⟨_,e i⟩,funext fun i => (mul_inv_cancel_left (x i) (y i)).symm⟩
  rintro ⟨z,rfl⟩ i j k
  obtain ⟨u,d,f⟩ := ok i j k
  obtain ⟨v,g,r⟩ := (A.unary_iff _ _).mp (z i).property j k
  refine ⟨u*v,(difference d).mpr (by rw [inv_mul_cancel_left]; exact g),?_⟩
  exact congrArg₂ (· * ·) f r

variable (A)

theorem half [Finite I] [∀ i, Finite (K i)] (h : ¬A.Full) :
    2*Nat.card (∀ i, ↥(A.unary i)) ≤ Nat.card (∀ i, K i) := by
  have lt := A.decrease h
  obtain ⟨d,e⟩ := Subgroup.card_dvd_of_injective _ A.emb_injective
  rw [e] at lt ⊢
  have hd : 2 ≤ d := by
    by_contra! bad
    rcases (show d = 0 ∨ d = 1 by omega) with rfl|rfl <;> simp at lt
  rw [mul_comm 2]
  exact Nat.mul_le_mul_left _ hd

end System
end QIso.Glue.Active
