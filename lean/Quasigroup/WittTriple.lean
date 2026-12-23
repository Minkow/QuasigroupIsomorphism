import Quasigroup.WittModel

/-! Three orthogonal vectors in dimension at least five. The third is outside the span of the first two. Their independence from one another is unnecessary. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Polar
open Module Parabolic Sesqui
universe v
variable {K X : Type v} [Field K] [AddCommGroup X] [Module K X]

namespace Model
variable (O : Model K X)

variable [FiniteDimensional K X]

theorem third (d : 5 ≤ finrank K X) (x y : X) :
    ∃ z : X, O.B x z = 0 ∧ O.B y z = 0 ∧ ∀ a b : K, a•x+b•y+z ≠ 0 := by
  let f := (O.B.right x).prod (O.B.right y)
  let g := (LinearMap.toSpanSingleton K X x).coprod (LinearMap.toSpanSingleton K X y)
  have h : ¬LinearMap.ker f ≤ LinearMap.range g := by
    intro e
    have u := Submodule.finrank_mono e
    have w := g.finrank_range_le
    have s := (LinearMap.range f).finrank_le
    have m := f.finrank_range_add_finrank_ker
    rw [finrank_prod,finrank_self] at w s
    omega
  obtain ⟨z,t,b⟩ := Set.not_subset.mp
    (show ¬(LinearMap.ker f : Set X) ⊆ LinearMap.range g from h)
  have a := LinearMap.mem_ker.mp t
  refine ⟨z,congrArg Prod.fst a,congrArg Prod.snd a,fun u v eq => b ⟨(-u,-v),?_⟩⟩
  change (-u) • x + (-v) • y = z
  rw [neg_smul,neg_smul,←neg_add]
  exact (eq_neg_of_add_eq_zero_right eq).symm

theorem triple (d : 5 ≤ finrank K X) :
    ∃ x y z : X, x ≠ 0 ∧ y ≠ 0 ∧ O.B x y = 0 ∧ O.B x z = 0 ∧ O.B y z = 0 ∧
      ∀ a b : K, a•x+b•y+z ≠ 0 := by
  letI := Module.finrank_pos_iff.mp (show 0 < finrank K X by omega)
  obtain ⟨x,h⟩ := exists_ne (0:X)
  let f := O.B.right x
  have r := (LinearMap.range f).finrank_le
  rw [finrank_self] at r
  have l := f.finrank_range_add_finrank_ker
  letI := Module.finrank_pos_iff.mp (show 0 < finrank K (LinearMap.ker f) by omega)
  obtain ⟨y,a⟩ := exists_ne (0:LinearMap.ker f)
  obtain ⟨z,b,c,e⟩ := O.third d x y
  exact ⟨_,_,_,h,fun u => a (Subtype.ext u),LinearMap.mem_ker.mp y.property,b,c,e⟩

end Model

end QIso.Polar

