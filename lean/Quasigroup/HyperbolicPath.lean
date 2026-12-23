import Quasigroup.BinaryLine

/-! Moving a hyperbolic pair of an alternating form. A second
rank-one path fixes the common first vector throughout. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Sesqui
open Module
universe u v w l
variable {K : Type u} [Field K] {V : Type v} [AddCommGroup V] [Module K V]
    {W : Type w} [AddCommGroup W] [Module K W]

namespace Form
variable (B : Form K V)

theorem partner {x : V} (ne : x ≠ 0) : ∃ z, B x z = 1 := by
  have h : ∃ z, B x z ≠ 0 := by
    by_contra! h
    exact ne (B.reg _ h)
  obtain ⟨z,t⟩ := h
  exact ⟨(B x z)⁻¹ • z,by rw [B.scale,inv_mul_cancel₀ t]⟩

theorem common {x y : V} (nx : x ≠ 0) (ny : y ≠ 0) : ∃ z, B x z ≠ 0 ∧ B y z ≠ 0 := by
  obtain ⟨u,hu⟩ := B.partner nx
  obtain ⟨v,hv⟩ := B.partner ny
  by_cases a : B x v = 0
  · by_cases b : B y u = 0
    · exact ⟨u+v,by rw [B.add,hu,a,add_zero]; exact one_ne_zero,
        by rw [B.add,b,zero_add,hv]; exact one_ne_zero⟩
    exact ⟨u,hu ▸ one_ne_zero,b⟩
  exact ⟨v,a,hv ▸ one_ne_zero⟩

variable [Finite V]

theorem vectors (alt : B.Alternating) {x y : V} (nx : x ≠ 0) (ny : y ≠ 0) :
    B.carries 0 x y := by
  obtain ⟨z,hz,kz⟩ := B.common nx ny
  exact B.join (B.align ((alt x).trans (alt z).symm)
    (by rw [alt]; exact fun h => hz (B.flip_zero h)))
    (B.align ((alt z).trans (alt y).symm) (by rw [alt]; exact kz))

theorem keep_first (alt : B.Alternating) {a x y : V} (ax : B a x = 1) (ay : B a y = 1) :
    B.carries a x y := by
  have fix : B x a = B y a := by rw [B.skew alt a,B.skew alt a y,ax,ay]
  by_cases d : B y x = 0
  · have fa : B (x+a) a = B x a := by rw [B.add_left,alt,add_zero]
    exact B.join (B.direct fa.symm ((alt x).trans (alt _).symm)
      (by rw [B.add_left,alt,ax,zero_add]; exact one_ne_zero))
      (B.direct (fa.trans fix) ((alt _).trans (alt y).symm)
        (by rw [B.add,d,zero_add,B.skew alt a y,ay,alt]; exact neg_ne_zero.mpr one_ne_zero))
  exact B.direct fix ((alt x).trans (alt y).symm) (by rw [alt]; exact d)

theorem hyperbolic (alt : B.Alternating) {a x b y : V} (ax : B a x = 1) (by' : B b y = 1) :
    ∃ g ∈ B.generated, g a = b ∧ g x = y := by
  have na : a ≠ 0 := fun e => by simp [e] at ax
  have nb : b ≠ 0 := fun e => by simp [e] at by'
  obtain ⟨g,hg,_,ga⟩ := B.vectors alt na nb
  have t : B b (g x) = 1 := ga ▸ ((B.contained hg) a x).trans ax
  obtain ⟨h,hh,hb,hx⟩ := B.keep_first alt t by'
  exact ⟨h*g,B.generated.mul_mem hh hg,(congrArg h ga).trans hb,hx⟩

end Form
end QIso.Sesqui
