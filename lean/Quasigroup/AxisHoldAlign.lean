import Quasigroup.AxisHoldFactor
import Quasigroup.AxisHoldSize

/-! Align one fixed coordinate block in the large summand with the image of any successful draw. One conjugator works for the whole inserted subgroup. -/
noncomputable section
set_option autoImplicit false
open scoped Classical Matrix
namespace QIso.AxisHold
open Matrix Glue.Frame Module AxisFrame SmallIndex
universe u v w t s
variable {K : Type v} [Field K] {I : Type w} [Fintype I] [DecidableEq I]
    {N : Type t} [Fintype N] [DecidableEq N] {J : Type s} [Fintype J] [DecidableEq J]
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 14600
set_option synthInstance.maxHeartbeats 190000

variable {P : Subgroup (SpecialLinearGroup N K)} (B : Block P)

variable (f : Split K I N)
    (spare : Fintype.card I < Fintype.card N)
    (y : Pair K (I → K) (N → K))

def draw (f : Split K I N) (spare : Fintype.card I < Fintype.card N)
    (y : Pair K (I → K) (N → K)) : SpecialLinearGroup N K :=
  Split.matrixOf (move f.valid (by rwa [finrank_pi,finrank_pi]) y) (special_move _ _ _)

theorem moved (spare : Fintype.card I < Fintype.card N)
    (h : Good (A B) (C B) y) (x : SpecialLinearGroup I K) :
    draw f spare y * f.push x * (draw f spare y)⁻¹ =
      (main B).push ((inner B y h).push x) := by
  rw [Split.nested]
  exact f.sends _ _ _ (by rw [both]; exact sends_move _ _ h.left) x

theorem align (e : I ↪ J) (large : Fintype.card J ≤ Fintype.card B.M)
    (more : Fintype.card I < Fintype.card B.M)
    (spare : Fintype.card I < Fintype.card N) (h : Good (A B) (C B) y) :
    ∃ F : SpecialLinearGroup J K →* SpecialLinearGroup N K,
      (∀ g, F g ∈ P) ∧ ∀ x : SpecialLinearGroup I K,
        F ((coord K e).push x) = draw f spare y * f.push x * (draw f spare y)⁻¹ := by
  obtain ⟨j⟩ : Nonempty (J ↪ B.M) := Function.Embedding.nonempty_of_card_le large
  let w := coord K j
  let z := w.nest (coord K e)
  let v := inner B y h
  obtain ⟨g,d,t⟩ := special (by rwa [finrank_pi,finrank_pi]) z.valid v.valid
  let m := Split.matrixOf g d
  let φ := (MulAut.conj m).toMonoidHom.comp w.push
  refine ⟨(main B).push.comp φ,fun _ => inside B _,fun x => ?_⟩
  rw [moved B f y spare h]
  apply congrArg (main B).push
  change m*w.push ((coord K e).push x)*m⁻¹ = v.push x
  rw [Split.nested]
  exact z.sends v g d t x

end QIso.AxisHold

