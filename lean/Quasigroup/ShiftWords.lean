import Quasigroup.WordSection
import Quasigroup.FlagFactors
import Quasigroup.ShiftEquation

/-! Test the translation image itself. The eight-row equations
carry the test to the compatible space and its actual cocycle quotient. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Shifts.Action
open Tensor Gluing
universe u v w r s t
variable {G : Type u} [Group G] {A : Type v} [AddCommGroup A]
    {I : Type w} {R : Type r} [AddCommGroup R] {p e d : ℕ}

variable (P : Action G I A R)

def place (a : A) : P.translations :=
  ⟨⟨imageRows P.L a,rows_le P.L (show imageRows P.L a ∈ (imageRows P.L).range
    from ⟨a,rfl⟩)⟩,a,rfl⟩

theorem place_onto : Function.Surjective P.place := by
  intro b
  obtain ⟨a,e⟩ := b.property
  exact ⟨a,Subtype.ext (Subtype.ext e)⟩

theorem place_size [Finite A] : Nat.card P.translations ≤ Nat.card A :=
  Nat.card_le_card_of_surjective _ P.place_onto

def imageAction : DistribMulAction G P.translations :=
  letI := P.linearAction
  Section.subAction P.translation_stable

def passes (s : Fin 3 → G) : Prop :=
  letI := P.imageAction
  wordAct P.translations s [0,1,2] = 0

theorem triple_rows {s : Fin 3 → G} (h : P.passes s) :
    diff (P.perm (s 0)⁻¹) (diff (P.perm (s 1)⁻¹) (diff (P.perm (s 2)⁻¹) P.L)) = 0 := by
  letI := P.imageAction
  funext i
  apply AddMonoidHom.ext
  intro a
  have eq : wordAct P.translations s [0,1,2] (P.place a) = 0 :=
    DFunLike.congr_fun (show wordAct P.translations s [0,1,2] = 0 from h) _
  exact congrArg (fun x : P.translations => x.val.val i) eq

theorem triple_space {s : Fin 3 → G} (h : P.passes s) :
    letI := P.linearAction
    wordAct P.Space s [0,1,2] = 0 := by
  letI := P.linearAction
  apply AddMonoidHom.ext
  intro x
  apply Subtype.ext
  exact triple P.L _ _ _ (P.triple_rows h) x.property

theorem triple_quotient {s : Fin 3 → G} (h : P.passes s) (b : I → R)
    (lands : ∀ g, P.error b g ∈ compatible P.L) :
    letI := P.linearAction
    letI := (P.descent b lands).act
    wordAct P.quotient s [0,1,2] = 0 := by
  letI := P.linearAction
  letI := (P.descent b lands).act
  exact (Section.quotient P.translation_stable (P.up b lands)).word_zero (P.triple_space h)

end QIso.Shifts.Action
