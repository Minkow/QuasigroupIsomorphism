import Quasigroup.ParaTriangular

/-! The last reading is a coboundary on the full upper radical. Its
potential is fixed by every linear map respecting the two halves. -/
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

abbrev EndLaw (s : Shape K) (F : Matrix I I K → A I K) :=
  Normalized s actU (actL s) F

def potential (c : K) : A I K :=
  AddMonoidHom.mk' (fun v => (0,c • v.2)) (by intro x y; simp [smul_add])

omit [DecidableEq I] [Fintype I] in
theorem potential_apply (c : K) (v : V I K) : potential c v = (0,c • v.2) := rfl

omit [DecidableEq I] in
theorem difference (X : Matrix I I K) (c : K) (v : V I K) :
    (actU X (potential c) - potential c : A I K) v = (scale c X v.2,0) := by
  change up X (potential c (up (-X) v)) - potential c v = _
  rw [potential_apply,potential_apply,up_apply,up_apply,scale_apply]
  simp only [zero_add,mulVec_smul,Prod.mk_sub_mk,sub_zero,sub_self]

variable {D : Matrix I I K → A I K} (h : EndLaw s D) (large : 5 ≤ Fintype.card I)
include h large

theorem strict (X : Matrix I I K) (m : s.Good X) : Strict (D X) := by
  have a := h.project (block .neg .pos) (turn .neg .pos s) (transformed _ _ s)
    (fun B Y _ _ => fix_lo B (D Y))
  have n (Y) (b : s.Good Y) : block .neg .pos (D Y) = 0 :=
    nonupper a large (.inl (by decide)) Y b
  have b := h.project (block .pos .pos) (turn .pos .pos s) (transformed _ _ s)
    (fun B Y _ t => fix_pos B (n Y t))
  have d := h.project (block .neg .neg) (turn .neg .neg s) (transformed _ _ s)
    (fun B Y _ t => fix_neg B (n Y t))
  exact ⟨n X m,nonupper b large (.inr (by decide)) X m,nonupper d large (.inl (by decide)) X m⟩

theorem upper_coboundary :
    ∃ c : K, ∀ X, s.Good X → D X = actU X (potential c) - potential c := by
  have a := h.project (block .pos .neg) (turn .pos .neg s) (transformed _ _ s)
    (fun B Y _ t => congrArg _ ((strict h large Y t).fixed B))
  obtain ⟨c,q⟩ := upper a large
  refine ⟨c,fun X m => AddMonoidHom.ext fun v => ?_⟩
  rw [(strict h large X m).form,difference,q X m]

end QIso.Parabolic
