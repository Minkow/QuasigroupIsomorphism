import Quasigroup.DigitCount

/-! The executable decoder tries the finite dictionary and falls back to the color at zero. All orders of a complete dictionary give identical answers. -/
set_option autoImplicit false
namespace QIso.Fourier.Predictor
open Finset
universe u v w t
variable {G : Type u} [Fintype G] {A : Type v} [DecidableEq A]
  (π : G → A) (u : G → Bool) (a : A)
variable {C : Type w} [Fintype C] {Y : Type t}
  (e : Y ↪ (C → Bool)) (f : G → Y) (L : List Y)

def lookup (y : Y) (s : C → Bool) :=
  (L.find? (fun z => decide (∀ c, e z c = s c))).getD y

theorem lookup_eq (all : ∀ y, y ∈ L) (y : Y) (s : C → Bool) :
    lookup e L y s = decode e y s := by
  unfold lookup
  cases j : L.find? (fun z => decide (∀ c, e z c = s c)) with
  | some z =>
    have h : ∀ c, e z c = s c := by simpa using List.find?_some j
    rw [← funext h,recover]
    rfl
  | none =>
    have v : ¬ ∃ z, e z = s := by
      rintro ⟨z,r⟩
      exact List.find?_eq_none.mp j z (all _) (decide_eq_true (congrFun r))
    rw [decode,dif_neg v]
    rfl

variable [AddCommGroup G]

def read (a : A) :=
  lookup e L (f 0) (fun c => countAt π (fun x => e (f x) c) a)

theorem read_eq (all : ∀ y, y ∈ L) : read π e f L a = dictionary e f π a := by
  rw [read,lookup_eq e L all,dictionary]
  congr 1
  funext c
  exact count_eq _ _ _

end QIso.Fourier.Predictor

