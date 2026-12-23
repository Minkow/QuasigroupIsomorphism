import Quasigroup.ParaRestriction

/-! Conjugation by an upper unitriangular matrix fixes the lower-left
reading. Vanishing there is needed before either diagonal reading is fixed. -/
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

omit [DecidableEq I] [Fintype I] in
theorem components (f : A I K) (v : V I K) :
    f v = f (v.1,0) + f (0,v.2) := by rw [←map_add]; simp

omit [DecidableEq I] in
theorem fix_lo (X : Matrix I I K) (f : A I K) :
    block .neg .pos (actU X f) = block .neg .pos f := by
  apply AddMonoidHom.ext
  intro v
  change (f (v + (-X) *ᵥ 0,0)).2 = (f (v,0)).2
  rw [mulVec_zero,add_zero]

omit [DecidableEq I] in
theorem fix_pos (X : Matrix I I K) {f : A I K} (h : block .neg .pos f = 0) :
    block .pos .pos (actU X f) = block .pos .pos f := by
  apply AddMonoidHom.ext
  intro v
  have e : (f (v,0)).2 = 0 := DFunLike.congr_fun h v
  change (up X (f (v + (-X) *ᵥ 0,0))).1 = (f (v,0)).1
  rw [mulVec_zero,add_zero,up_apply,e,mulVec_zero,add_zero]

omit [DecidableEq I] in
theorem fix_neg (X : Matrix I I K) {f : A I K} (h : block .neg .pos f = 0) :
    block .neg .neg (actU X f) = block .neg .neg f := by
  apply AddMonoidHom.ext
  intro v
  have e (w) : (f (w,0)).2 = 0 := DFunLike.congr_fun h w
  change (f (0 + (-X) *ᵥ v,v)).2 = (f (0,v)).2
  rw [components f (_,v),Prod.snd_add,e,zero_add]

structure Strict (f : A I K) : Prop where
  lo : block .neg .pos f = 0
  pos : block .pos .pos f = 0
  neg : block .neg .neg f = 0

omit [DecidableEq I] [Fintype I] in
theorem Strict.form {f : A I K} (h : Strict f) (v : V I K) :
    f v = (block .pos .neg f v.2,0) := by
  have e : f (v.1,0) = 0 :=
    Prod.ext (DFunLike.congr_fun h.pos _) (DFunLike.congr_fun h.lo _)
  rw [components f v,e,zero_add]
  exact Prod.ext rfl (DFunLike.congr_fun h.neg _)

omit [DecidableEq I] in
theorem Strict.fixed (X : Matrix I I K) {f : A I K} (h : Strict f) :
    actU X f = f := by
  apply AddMonoidHom.ext
  intro v
  change up X (f (up _ v)) = f v
  rw [h.form,h.form v,up_apply,up_apply,mulVec_zero,add_zero]

end QIso.Parabolic
