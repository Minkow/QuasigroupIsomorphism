import Quasigroup.MedianBall

/-! Computing the product from finite sets requires only counts, integer multiplication and exact division. -/
set_option autoImplicit false
namespace QIso.Median
open Finset
universe u v w t s i j
open Sampler Interpolate
variable {G : Type u} [AddCommGroup G] [Fintype G] [DecidableEq G]
  {U V : AddSubgroup G} {P : Finset G} {k : ℕ} {xs : List G}
variable {I : Type v} {F : Finset I} {T : I → Finset G} {S : I → AddSubgroup G}

omit [DecidableEq G] [Fintype G] in
theorem names_card (rep : Names P U) : P.card = Nat.card U := by
  have a : (↑P : Set G) = U := Set.ext rep
  change P.card = Nat.card ↥(U : Set G)
  rw [← a,Nat.card_eq_fintype_card]
  exact (Fintype.card_coe P).symm

omit [Fintype G] in
theorem names_inter {Q : Finset G} (e : Names P U) (v : Names Q V) :
    Names (P ∩ Q) (U ⊓ V) := by
  intro x
  rw [mem_inter,e x,v x,AddSubgroup.mem_inf]

theorem recorded (l : List G) : Names (hull l) (gen l) := hull_iff l

def integer (P Q : Finset G) := P.card*Q.card / (P ∩ Q).card^2

theorem integer_exact {Q : Finset G} (e : Names P U) (v : Names Q V) :
    integer P Q = gap U V := by
  rw [integer,names_card e,names_card v,names_card (names_inter e v),fraction]

def weight (F : Finset I) (T : I → Finset G) (l : List G) :=
  let A := hull l
  ∏ i ∈ F, integer A (T i)

theorem weight_exact (h : ∀ i ∈ F, Names (T i) (S i)) (l : List G) :
    weight F T l = score F S (gen l) :=
  prod_congr rfl fun i a => integer_exact (recorded l) (h i a)

def noWorse (F : Finset I) (T : I → Finset G) (l m : List G) : Bool :=
  decide (weight F T l ≤ weight F T m ∧
    (weight F T l = weight F T m → (hull m).card ≤ (hull l).card))

theorem compare_exact (h : ∀ i ∈ F, Names (T i) (S i)) (l m : List G) :
    noWorse F T l m = true ↔ score F S (gen l) ≤ score F S (gen m) ∧
    (score F S (gen l) = score F S (gen m) → Nat.card (gen m) ≤ Nat.card (gen l)) := by
  rw [noWorse,decide_eq_true_eq,weight_exact h,weight_exact h,
    names_card (recorded _),names_card (recorded _)]

end QIso.Median

