import Quasigroup.PaletteDigits

/-! Compress to the source alphabet. An unknown target label is replaced by a fixed source label, which can enlarge candidate lists but cannot remove a true transporter. Decoding the dictionary preserves the error set exactly. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Palette
open Finset Plot
universe u v w i j z
variable {s t : Shape.{u}} {B C : Block.{u}} {Y : Type v}
  {K r W l d : ℕ}
open Fourier Predictor Forecast
variable {T n : ℕ}

variable (f : Cell s → Y)

theorem after_recode {Z : Type w} (c : Y → Z) (r : ℕ) :
    (univ.image (observe (I := Fin r) (c ∘ f))).card ≤
      (univ.image (observe (I := Fin r) f)).card := by
  let project := fun q : Triple (Fin r) → Y => c ∘ q
  have h := card_image_le (s := univ.image (observe (I := Fin r) f)) (f := project)
  rw [image_image] at h
  exact h

theorem distinguishes : Function.Injective (decode f) := by
  intro x y e
  exact Subtype.ext e

def restoreKey (a : Key s (Alphabet f)) : Key s Y where
  m := a.m
  positive := a.positive
  k := a.k
  q := a.q
  linear := a.linear
  lookup := decode f ∘ a.lookup

theorem same_errors (a : Key s (Alphabet f)) :
    (fun x => (restoreKey f a).evaluate x ≠ f x) =
      (fun x => a.evaluate x ≠ (encode f ∘ f) x) := by
  funext x
  change (decode f (a.evaluate x) ≠ f x) = _
  simp only [Function.comp_apply,ne_eq,← (distinguishes f).eq_iff (a := a.evaluate x)
    (b := encode f (f x)),restore]

theorem decode_key (h : Accurate (encode f ∘ f) n d) : Accurate f n d := by
  obtain ⟨a,m,u,e⟩ := h
  refine ⟨restoreKey f a,m,u,?_⟩
  rw [same_errors]
  exact e

def enumeration (X : Type w) [Fintype X] := (univ : Finset X).toList

theorem all (X : Type w) [Fintype X] (x : X) : x ∈ enumeration X :=
  mem_toList.mpr (mem_univ _)

theorem entries (X : Type w) [Fintype X] : (enumeration X).length = Fintype.card X :=
  by rw [enumeration,length_toList,card_univ]

end QIso.Palette

