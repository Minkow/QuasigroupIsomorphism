import Quasigroup.ParaSpace

/-! Only project to a coordinate after proving that the upper radical
acts trivially on its current values. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Parabolic
open Matrix
universe u v w r
variable {K : Type u} [Field K] {I : Type v} [DecidableEq I]
    {i j k l a b : I} {x y t : K}

open Side
variable {s : Shape K} {d e : Side}

variable [Fintype I]

structure Normalized (s : Shape K) {W : Type w} [AddCommGroup W]
    (U : Matrix I I K → W → W) (T : I → I → K → W → W) (F : Matrix I I K → W) : Prop where
  cocycle : ∀ X Y, s.Good X → s.Good Y → F (X+Y) = F X + U X (F Y)
  equiv : ∀ k i t, k ≠ i → ∀ X, s.Good X → s.Good (s.shift k i t X) →
    F (s.shift k i t X) = T k i t (F X)

variable {W : Type w} [AddCommGroup W] {L : Type r} [AddCommGroup L]
    {U : Matrix I I K → W → W} {T : I → I → K → W → W} {F : Matrix I I K → W}

theorem Normalized.project (h : Normalized s U T F) (q : W →+ L)
    (S : I → I → K → L → L)
    (symmetry : ∀ k i t w, q (T k i t w) = S k i t (q w))
    (fixed : ∀ X Y, s.Good X → s.Good Y → q (U X (F Y)) = q (F Y)) :
    Rule s S (fun X => q (F X)) := by
  refine ⟨fun X Y a b => ?_,fun k i t ne X m n => ?_⟩
  · rw [h.cocycle X Y a b,map_add,fixed X Y a b]
  rw [h.equiv k i t ne X m n,symmetry]

abbrev VectorLaw (s : Shape K) (F : Matrix I I K → V I K) :=
  Normalized s (fun X => up X) (fun k i t => parallel s k i t) F

variable {D : Matrix I I K → V I K}

theorem vector_zero (h : VectorLaw s D) (large : 5 ≤ Fintype.card I)
    (X : Matrix I I K) (m : s.Good X) : D X = 0 := by
  have lo := h.project (read .neg) (Side.neg.vec s) (projected .neg s)
    (fun _ _ _ _ => rfl)
  have hi := h.project (read .pos) (Side.pos.vec s) (projected .pos s) (by
    intro A B _ b
    have n : (D B).2 = 0 := natural lo large B b
    change (D B).1 + A *ᵥ (D B).2 = (D B).1
    rw [n,mulVec_zero,add_zero])
  exact Prod.ext (natural hi large X m) (natural lo large X m)

end QIso.Parabolic
