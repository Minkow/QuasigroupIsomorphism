import Quasigroup.QuotientSoluble

/-! Separate correctness for arbitrary permutation groups from the
exponent in the work estimate. For m labels the tour always stops
after at most m^m iterations. The procedure never needs to know
a literature constant or even the solvability of the image. -/
set_option autoImplicit false
namespace QIso.Soluble
open Short Schreier Finset
universe u v w
variable {G : Type u} [Group G] {X : Type v} [MulAction G X]
variable [DecidableEq X] {S : List G} {D : Finset X} {R : Finset (X × X)}

open Factors

def Bound (S : List G) (X : Type v) [MulAction G X] [DecidableEq X] (β n : ℕ) :=
  ∀ T : List G, groupOf T ≤ groupOf S → ∀ (D : Finset X) (R : Finset (X × X)),
    D.card ≤ n → ∀ p : Division T D R, Nat.card p.action.range ≤ (blocks D R).card^β

variable {β n k : ℕ}

theorem Bound.restrict {T : List G} (h : Bound S X β n) (le : groupOf T ≤ groupOf S) :
    Bound T X β n :=
  fun V m => h V (m.trans le)

theorem Bound.limit (h : Bound S X β n) (le : k ≤ n) : Bound S X β k :=
  fun T m D R hD => h T m D R (hD.trans le)

theorem Division.universal (p : Division S D R) :
    Nat.card p.action.range ≤ (blocks D R).card^(blocks D R).card := by
  have h : Nat.card p.action.range ≤ Nat.card (Label D R → Label D R) :=
    Nat.card_le_card_of_injective (fun g : p.action.range => (g.val : Label D R → Label D R))
      (fun _ _ e => Subtype.ext (Equiv.ext (congrFun e)))
  rwa [Nat.card_eq_fintype_card (α := Label D R → Label D R),
    Fintype.card_fun,Fintype.card_coe] at h

theorem always (S : List G) (X : Type v) [MulAction G X] [DecidableEq X] (n : ℕ) :
    Bound S X n n := by
  intro T _ D R e p
  exact p.universal.trans (Nat.pow_le_pow_right (lt_trans Nat.zero_lt_one p.many)
    ((Finset.card_image_le (f := piece D R)).trans e))

theorem polynomial {a : ℝ} (order : PrimitivePrice.{v}) (linear : PrimitiveLinear.{v} a)
    (power : linearConstant a + 1 ≤ β) (sol : SolubleOn S X) (n : ℕ) :
    Bound S X β n :=
  fun _ h _ _ _ p => p.image_size order linear power (sol.restrict h)

end QIso.Soluble
