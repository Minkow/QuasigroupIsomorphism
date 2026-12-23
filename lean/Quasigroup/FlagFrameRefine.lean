import Quasigroup.FlagFramePrice

/-! Use one exit covering all original solutions. Correct only the diagonal occurrence named by the exit. No determinant constraint is inherited by any child. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FlagFrame
open Carry Wiring Geometry Entropy.Window
universe u v w z
variable {B : Axis.{u}} {m n d : ℕ} {τ : ℝ}
open Finset
variable {I : Type v} {A : I → Axis.{u}}
namespace Atlas
variable (F : Atlas A)
variable [Fintype I]
variable {t : ℝ} {i : I}
variable {S : F.stabilizer → Prop}
open Wiring.Copies DiagonalAction Concentration
variable {η : ℝ}

abbrev projected (S : F.stabilizer → Prop) (u : Changes F.block) :=
  ∃ g, S g ∧ F.diagonal g = u

theorem by_names (j : F.Key) (s : Bool) (w : 0 < η*d)
    (h : Names (oriented (F.block j) s) d η (images F.block (F.projected S) (j,s))) :
    F.Divide (η*d) S := by
  let B := oriented (F.block j) s
  let f := orientedAction (F.block j) s
  obtain ⟨m,x,L,p,_,u,c,y,h⟩ := h
  have z : 0 < logOrder (spanOf B x) :=
    lt_of_lt_of_le (Nat.cast_pos.mpr p) (length_price B u p).2
  apply F.candidates j (j.2.val.slot.points s (spanOf B x).toAddSubgroup z)
    (fun a => f a ∘ x) L
  · exact fun a => name_cost B w u p a c
  · exact fun g m => h _ ⟨_,⟨g,m,rfl⟩,rfl⟩
  · intro v k
    obtain ⟨a,rfl⟩ := name_rep B u (y v k)
    obtain ⟨a,rfl⟩ := unorient (F.block j) s a
    exact ⟨a,rfl⟩
  intro a b e
  change pointwise B _ (f (a⁻¹*b))
  rw [map_mul,map_inv]
  exact agree B x _ _ e

theorem by_split (j : F.Key) (s : Bool) (w : 0 < η*d)
    (pr : Real.logb 2 (F.block j).p ≤ η*d)
    (h : Split (oriented (F.block j) s) d η (η^2) (images F.block (F.projected S) (j,s))) :
    F.Divide (η*d) S := by
  let B := oriented (F.block j) s
  let f := orientedAction (F.block j) s
  obtain ⟨L,M,l,r,c,y,h⟩ := h
  have a : η*d/2 ≤ logOrder L :=
    (Real.le_logb_iff_rpow_le (by norm_num) (Nat.cast_pos.mpr Nat.card_pos)).mpr l
  have b : η*d ≤ Real.logb 2 L.toAddSubgroup.index :=
    (Real.le_logb_iff_rpow_le (by norm_num) (Nat.cast_pos.mpr Nat.card_pos)).mpr r
  apply F.candidates j (j.2.val.slot.cut s L.toAddSubgroup w a ((half_le_self w.le).trans b))
    (fun a => subImage B.p (f a) L) M
  · exact fun i => split_cost B (by unfold B; rwa [characteristic]) i c
  · exact fun g m => h _ ⟨_,⟨g,m,rfl⟩,rfl⟩
  · intro V k
    obtain ⟨a,rfl⟩ := subgroup_rep B L V (y V k)
    obtain ⟨a,rfl⟩ := unorient (F.block j) s a
    exact ⟨a,rfl⟩
  intro a b e
  change setwise B _ (f (a⁻¹*b))
  rw [map_mul,map_inv]
  exact same_subspace B L _ _ e

theorem refine (w : 0 < η*d) (pr : ∀ i, Real.logb 2 (A i).p ≤ η*d)
    (h : Refine F.block d η (η^2) (F.projected S)) : F.Divide (η*d) S := by
  obtain ⟨⟨j,s⟩,a|a⟩ := h
  · exact F.by_names j s w a
  exact F.by_split j s w (pr j.1) a

end Atlas

end QIso.FlagFrame

