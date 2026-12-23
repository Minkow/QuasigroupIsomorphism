import Quasigroup.HyperbolicPlaneLift

/-! Every other plane fixes the two test axes and their partners pointwise. The order-two action negates all four. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Hyperbolic
open Parabolic
universe u v w z
variable {K : Type u} [Field K] {I : Type v} [Fintype I]
    {s : Shape K} {x y a b u v w z : V I K}
variable {g h : Aut I K} {S : List (V I K)}
variable {P : Subgroup (Aut I K)} {d : Bool}
open Matrix Planes Planes.PlanarSL
variable [DecidableEq I] {D : Type w} [Fintype D] [DecidableEq D]
    (s : Shape K) (e : I ≃ Fin 2 × D) (j a : D)

theorem fixed_pos (A : PlanarSL.Small K) (h : a ≠ j) (k : Fin 2) :
    actOn s e j A (pos K (e.symm (k,a))) = pos K (e.symm (k,a)) := by
  rw [actOn_pos,pos]
  congr 1
  funext i
  obtain ⟨⟨l,b⟩,rfl⟩ := e.symm.surjective i
  by_cases t : b = a
  · subst b
    simp [entries,h,Matrix.one_apply,Pi.single_apply]
  simp [entries,t]

theorem fixed_neg (A : PlanarSL.Small K) (h : a ≠ j) (k : Fin 2) :
    actOn s e j A (neg K (e.symm (k,a))) = neg K (e.symm (k,a)) := by
  apply actOn_neg s e j a A k
  intro z
  rw [neg_read,actOn_read,if_neg h,one_mulVec]

theorem minus_pos (k : Fin 2) :
    actOn s e j (minus K) (pos K (e.symm (k,j))) = -pos K (e.symm (k,j)) := by
  rw [actOn_pos,pos]
  apply Prod.ext
  · funext i
    obtain ⟨⟨l,b⟩,rfl⟩ := e.symm.surjective i
    by_cases t : b = j
    · subst b
      simp [entries,minus,high,Matrix.one_apply,Pi.single_apply]
    simp [entries,t,high]
  simp [high]

omit [DecidableEq I] in
theorem form_neg (x y : V I K) : s.form x (-y) = -s.form x y := by
  rw [←neg_one_smul K y,scale',map_neg,map_one,neg_one_mul]

theorem minus_neg (k : Fin 2) :
    actOn s e j (minus K) (neg K (e.symm (k,j))) = -neg K (e.symm (k,j)) := by
  apply actOn_neg s e j j (minus K) k
  intro z
  rw [form_neg,neg_read,actOn_read,if_pos rfl]
  change -((- (1 : Matrix (Fin 2) _ K) *ᵥ _) _) = _
  rw [neg_mulVec,one_mulVec,Pi.neg_apply,neg_neg]

end QIso.Hyperbolic

