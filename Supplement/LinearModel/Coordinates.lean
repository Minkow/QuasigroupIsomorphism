import Supplement.LinearModel.Column

/-!
# Coordinates of the recovered module

Use one auxiliary index to return to the initial row. The return
operator is independent of this choice and of the factorization of
its field parameter. All coordinate maps are additive.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.LinearModel
open Matrix Subgroup BlockTest Steinberg Commuting
universe u v w
variable {K : Type u} [Field K] {N : Type} [Fintype N] [DecidableEq N]
  {V : Type v} [AddCommGroup V] {G : Type w} [Group G] {i j k l : N}
variable {R : SpecialLinearGroup N K →* Ops V}
variable {v : V} {r s : N}

def coord (R : SpecialLinearGroup N K →* Ops V) (v : V) (ji : j ≠ i) (k : N) (a : K) :=
  if d : k ≠ i then dx R d a v else dx R ji.symm a (dx R ji 1 v)

namespace Column
variable (x : Column R i v) (z : ParallelZero R)

theorem outside (ji : j ≠ i) (ki : k ≠ i) (a : K) : coord R v ji k a = dx R ki a v :=
  dif_pos ki

theorem initial (ji : j ≠ i) (a : K) : coord R v ji i a = dx R ji.symm a (dx R ji 1 v) :=
  dif_neg (not_not.mpr rfl)

include z in
theorem plus (ji : j ≠ i) (k : N) (a b : K) :
    coord R v ji k (a+b) = coord R v ji k a + coord R v ji k b := by
  by_cases ki : k = i
  · subst k; rw [initial,initial,initial,z.plus,AddMonoidHom.add_apply]
  rw [outside ji ki,outside ji ki,outside ji ki,z.plus,AddMonoidHom.add_apply]

include x z

theorem position (ji : j ≠ i) (k : N) (a : K) : Column R k (coord R v ji k a) := by
  by_cases t : k = i
  · subst k; rw [initial]
    exact (x.transport z ji 1).transport z _ _
  rw [outside ji t]
  exact x.transport z _ _

variable (h : 5 ≤ Fintype.card N)
include h

theorem back_step (ji : j ≠ i) (ki : k ≠ i) (a b : K) :
    dx R ki.symm a (dx R ki b v) = coord R v ji i (a*b) := by
  obtain ⟨t,ti,tj,tk,_⟩ := Coefficient.pick4 h i j k k
  rw [initial,x.change z ki ti tk.symm,x.change z ji ti tj.symm,mul_one]

theorem act (ji : j ≠ i) (rs : r ≠ s) (a b : K) :
    dx R rs a (coord R v ji s b) = coord R v ji r (a*b) := by
  by_cases u : s = i
  · subst s
    obtain ⟨t,ti,tr,_,_⟩ := Coefficient.pick4 h i r i r
    rw [←mul_one b,←x.back_step z h ji ti,z.chain rs ti.symm tr.symm,
      (x.transport z ti 1) rs ti.symm,map_zero,add_zero,
      x.compose z rs tr.symm ti,mul_one,mul_one,outside ji rs]
  rw [outside ji u]
  by_cases w : r = i
  · subst r; exact x.back_step z h ji u _ _
  rw [x.compose z w rs u,outside ji w]

end Column
end QIso.Supplement.LinearModel
