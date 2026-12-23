import Quasigroup.SignedMaskInvariant

/-! Restrict to an arbitrary set of signed pairs and extend by zero.
These are actual inverse maps on the retained coordinate subspace. -/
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

variable {G : Type w} [Group G] [DistribMulAction G (V I K)]

open Moving
variable {g r : G} {H D : Subgroup G}

variable {F : Component s I G} {C J B : Set I} {form : Bool}

variable {z v w : V I K}

def crop (K : Type u) [Field K] (C : Set I) : V I K →+ V C K where
  toFun z := (fun i => z.1 i.val,fun i => z.2 i.val)
  map_zero' := rfl
  map_add' _ _ := rfl

def fill (C : Set I) (x : C → K) : I → K :=
  fun i => if m : i ∈ C then x ⟨i,m⟩ else 0

def pad (K : Type u) [Field K] (C : Set I) : V C K →+ V I K where
  toFun z := (fill C z.1,fill C z.2)
  map_zero' := by ext i <;> simp [fill]
  map_add' u v := by ext i <;> by_cases m : i ∈ C <;> simp [fill,m]

variable {z' : V C K} {i' j' : C}

omit [Fintype I] [DecidableEq I] in
theorem crop_pad (z' : V C K) : crop K C (pad K C z') = z' := by
  ext i <;> simp [crop,pad,fill]

omit [Fintype I] [DecidableEq I] in
theorem pad_crop (C : Set I) (z : V I K) : pad K C (crop K C z) = mask K C z := by
  ext i <;> by_cases m : i ∈ C <;> simp [crop,pad,fill,mask,m]

omit [Fintype I] [DecidableEq I] in
theorem pad_inj (K : Type u) [Field K] (C : Set I) : Function.Injective (pad K C) :=
  Function.LeftInverse.injective (g := crop K C) crop_pad

omit [Fintype I] [DecidableEq I] in
theorem pad_row (d : Side) (i : C) (z' : V C K) :
    row d i.val (pad K C z') = row d i z' := by
  cases d
  · exact dif_pos i.property
  exact dif_pos i.property

omit [Fintype I] [DecidableEq I] in
theorem pad_off (d : Side) (m : i ∉ C) (z' : V C K) :
    row d i (pad K C z') = 0 := by
  cases d <;> exact dif_neg m

theorem pad_band (z' : V C K) : pad K C z' ∈ band K (whole C pos) :=
  supported_iff.mpr fun d _ m => pad_off d m z'

def toBand (K : Type u) [Field K] (C : Set I) : V C K ≃+ band K (whole C pos) where
  toFun z := ⟨pad K C z,pad_band z⟩
  invFun z := crop K C z.val
  left_inv := crop_pad
  right_inv z := Subtype.ext ((pad_crop C z.val).trans (mask_id z))
  map_add' z t := Subtype.ext (map_add (pad K C) z t)

end QIso.Signed
