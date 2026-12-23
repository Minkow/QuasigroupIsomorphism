import Quasigroup.RankOne

/-! A common fixed vector is retained throughout a path of rank-one
isometries. This will allow the second vector of a hyperbolic pair
to be moved while the first stays fixed. -/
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

def carries (a x y : V) := ∃ g ∈ B.generated, g a = a ∧ g x = y

theorem refl (a x : V) : B.carries a x x := ⟨1,Subgroup.one_mem _,rfl,rfl⟩

theorem join {a x y z : V} (xy : B.carries a x y) (yz : B.carries a y z) : B.carries a x z := by
  obtain ⟨g,hg,ga,gx⟩ := xy
  obtain ⟨h,hh,ha,hy⟩ := yz
  exact ⟨h*g,B.generated.mul_mem hh hg,(congrArg h ga).trans ha,(congrArg h gx).trans hy⟩

theorem twice {x : V} (nx : B x x ≠ 0) (t : K) : B.σ (B.σ t) = t := by
  have h := B.swap (t • x) x
  rw [B.scale,B.scale_left,map_mul,mul_left_comm,← B.swap] at h
  exact mul_right_cancel₀ nx h.symm

def Phase := ∃ c : K, c ≠ 1 ∧ B.σ c * c = 1

theorem no_phase {x : V} (nx : B x x ≠ 0) (no : ¬B.Phase) :
    1 + (1:K) = 0 ∧ (∀ t, B.σ t = t) ∧ B.ε = 1 := by
  have minus : (-1:K) = 1 := by
    by_contra ne
    exact no ⟨-1,ne,by simp⟩
  have id (t : K) : B.σ t = t := by
    by_cases z : t = 0
    · rw [z,map_zero]
    by_contra h
    apply no
    refine ⟨B.σ t/t,fun e => h (by simpa only [one_mul] using (div_eq_iff z).mp e),?_⟩
    rw [map_div₀,B.twice nx,div_mul_div_comm,mul_comm]
    exact div_self (mul_ne_zero ((map_ne_zero_iff B.σ B.σ.injective).mpr z) z)
  refine ⟨by simpa only [minus] using (neg_add_cancel (1:K)),id,?_⟩
  have h := B.swap x x
  rw [id] at h
  exact mul_right_cancel₀ nx (h.symm.trans (one_mul _).symm)

variable [Finite V]

theorem direct {a x y : V} (fix : B x a = B y a) (eq : B x x = B y y)
    (ne : B y x ≠ B x x) : B.carries a x y := by
  have s : B (x-y) x ≠ 0 := by rw [B.sub_left]; exact sub_ne_zero.mpr (Ne.symm ne)
  have h := B.denominator eq s
  refine ⟨_,B.move_mem h,?_,?_⟩
  · change a - (B (x-y) a / B (x-y) x) • (x-y) = a
    rw [B.sub_left,fix,sub_self,zero_div,zero_smul,sub_zero]
  change x - (B (x-y) x / B (x-y) x) • (x-y) = y
  rw [div_self s,one_smul,sub_sub_cancel]

theorem align {x y : V} (eq : B x x = B y y) (ne : B y x ≠ B x x) :
    B.carries 0 x y := B.direct (by simp) eq ne

end Form
end QIso.Sesqui
