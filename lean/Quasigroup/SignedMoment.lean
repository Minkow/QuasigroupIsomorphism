import Quasigroup.SignedAmbient

/-! A shear on the opposite half adds the second reference row. One
preceding shear turns this into a replacement by the second row. -/
noncomputable section
set_option autoImplicit false
open scoped Classical TensorProduct
namespace QIso.Signed
open Parabolic Parabolic.Side Detection Tensor
universe u v w r l i j t m
variable {K : Type u} [Field K] {I : Type v} [DecidableEq I]
  {s : Shape K} {i j k a b c : I} {d e f : Side} {x y : K}
local notation "End" => AddMonoid.End

variable [Fintype I]

variable (P : Fin 6 ↪ I) {L N : Set (Side × I)}

def Clear (P : Fin 6 ↪ I) (L : Set (Side × I)) := ∀ r, Away L (P r)

def last (P : Fin 6 ↪ I) (s : Shape K) (e : Side) :=
  step s (opp e) (P 3) (P 4) 1

def middle (P : Fin 6 ↪ I) (s : Shape K) (e : Side) :=
  last P s e * step s (opp e) (P 4) (P 3) (-1)

theorem last_twin (s : Shape K) (e : Side) (z : V I K) :
    twin s e (P 3) (last P s e z) = twin s e (P 3) z + twin s e (P 4) z := by
  change sign s e * row (opp e) (P 3) (step s (opp e) (P 3) (P 4) 1 z) =
    sign s e * row (opp e) (P 3) z + sign s e * row (opp e) (P 4) z
  rw [step_hit,one_mul,mul_add]

theorem middle_twin (s : Shape K) (e : Side) (z : V I K) :
    twin s e (P 3) (middle P s e z) = twin s e (P 4) z := by
  rw [middle,prod_apply,last_twin]
  let m := step s (opp e) (P 4) (P 3) (-1) z
  change sign s e * row (opp e) (P 3) m + sign s e * row (opp e) (P 4) m =
    sign s e * row (opp e) (P 4) z
  unfold m
  rw [step_miss s _ (P.injective.ne (show (3:Fin 6) ≠ 4 by decide)),step_hit,
    ←mul_add,neg_one_mul,add_comm (row _ (P 4) z),←add_assoc,add_neg_cancel,zero_add]

theorem Clear.keeps {P : Fin 6 ↪ I} (h : Clear P L) (s : Shape K) (d : Side)
    (i j : Fin 6) (x : K) (a : band K L) (z : V I K) :
    signal s a.val (step s d (P i) (P j) x z) = signal s a.val z := by
  rw [step_apply,map_add,map_add,(h i).vanish,(h j).vanish,add_zero,add_zero]

theorem Clear.last_eq {P : Fin 6 ↪ I} (h : Clear P L) (s : Shape K) (e : Side)
    (a : band K L) (z : V I K) : signal s a.val (last P s e z) = signal s a.val z :=
  h.keeps _ _ _ _ _ _ _

theorem Clear.middle_eq {P : Fin 6 ↪ I} (h : Clear P L) (s : Shape K) (e : Side)
    (a : band K L) (z : V I K) : signal s a.val (middle P s e z) = signal s a.val z := by
  rw [middle,prod_apply,h.last_eq,h.keeps]

variable {G : Type w} [Group G] [DistribMulAction G (V I K)]

theorem Levi.last_move (h : Levi s I G) (e : Side) : Realizes G (last P s e) :=
  h _ _ _ (P.injective.ne (show (3:Fin 6) ≠ 4 by decide)) _

theorem Levi.middle_move (h : Levi s I G) (e : Side) : Realizes G (middle P s e) :=
  (h.last_move P e).mul (h _ _ _ (P.injective.ne (show (4:Fin 6) ≠ 3 by decide)) _)


end QIso.Signed
