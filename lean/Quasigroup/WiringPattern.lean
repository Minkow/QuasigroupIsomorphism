import Quasigroup.WiringMarkers

/-! A table may repeat a type with either sign. Assign a distinct position to each argument within its signed type and extend every input tuple independently. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Wiring
open Plot Palette Finset Carry Glue
universe u v w z t
variable {I : Type v} (A : I → Axis.{u}) {Z : Type w} {J : Type z}
  {d T W a n : ℕ} {η ζ : ℝ}
namespace Copies

structure Pattern (I : Type v) (a : ℕ) where
  len : ℕ
  name : Fin len → Label I
  fit : ∀ t, Fintype.card {i // name i = t} ≤ a+1

def ofLength (l : ℕ) (f : Fin l → Label I) (h : l ≤ a+1) : Pattern I a where
  len := l
  name := f
  fit _ := (Fintype.card_le_of_injective Subtype.val Subtype.val_injective).trans
    ((Fintype.card_fin l).trans_le h)

variable (P : Pattern I a)

def wire (t : Label I) : {i // P.name i = t} ↪ Fin (a+1) :=
  Classical.choice (Function.Embedding.nonempty_of_card_le (by
    rw [Fintype.card_fin]
    exact P.fit t))

def position (P : Pattern I a) (i : Fin P.len) : Place I a :=
  (P.name i,wire P (P.name i) ⟨i,rfl⟩)

theorem wire_at {t : Label I} (x : {i // P.name i = t}) :
    position P x.val = (t,wire P t x) := by
  obtain ⟨i,rfl⟩ := x
  rfl

theorem distinct : Function.Injective (position P) := by
  intro i j h
  let v : {k // P.name k = P.name i} := ⟨j,(congrArg Prod.fst h).symm⟩
  exact congrArg Subtype.val ((wire P (P.name i)).injective
    (show wire P _ ⟨i,rfl⟩ = wire P _ v from congrArg Prod.snd (h.trans (wire_at P v))))

abbrev Input := (i : Fin P.len) → (axis A (P.name i)).V

def read (x : Points A a) : Input A P := fun i => x (position P i)

def fill (x : Input A P) : Points A a :=
  ∑ i, Pi.single (position P i) (x i)

theorem recovers (x : Input A P) : read A P (fill A P x) = x := by
  funext i
  change (∑ j, (Pi.single (position P j) (x j) : Points A a)) (position P i) = x i
  rw [sum_apply,sum_eq_single_of_mem i (mem_univ _),Pi.single_eq_same]
  intro j _ h
  exact Pi.single_eq_of_ne (fun e => h ((distinct P e).symm)) _

def change (g : Changes A) (x : Input A P) : Input A P := fun i =>
  orientedAction (A (P.name i).1) (P.name i).2 (g (P.name i).1) (x i)

theorem changed (g : Changes A) (x : Points A a) :
    read A P (act (slots A a) (copy A a g) x) = change A P g (read A P x) := rfl

end Copies
end QIso.Wiring

