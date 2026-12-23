import Quasigroup.EliminationDirection

/-! A pivot changes both the offset and the kernel. An equation with
no pivot either leaves the flat unchanged or makes it empty. -/
set_option autoImplicit false
namespace QIso.Elimination
universe u v w i t
variable {K : Type u} [Field K] {C : Type v}

open Submodule
variable {V : Type w} [AddCommGroup V] [Module K V]

namespace Storage
variable (S : Storage K V C) (r : Equation K V) (D : Flat C) (y : C)

theorem offset :
    S.val (S.next r D y).center =
      S.val D.center + ((r.rhs - r.form (S.val D.center)) * (r.form (S.val y))⁻¹) • S.val y :=
  S.law _ _ _

theorem offset_ok (h : r.form (S.val y) ≠ 0) :
    r.Holds (S.val (S.next r D y).center) := by
  rw [Equation.Holds,offset,map_add,map_smul,smul_eq_mul,mul_assoc,inv_mul_cancel₀ h,
    mul_one,add_sub_cancel]

theorem offset_mem (m : y ∈ D.dirs) : S.inFlat D (S.val (S.next r D y).center) := by
  rw [inFlat,offset,add_sub_cancel_left]
  exact (S.direction D).smul_mem _ (S.member D m)

theorem slice (m : y ∈ D.dirs) (h : r.form (S.val y) ≠ 0) (x : V) :
    S.inFlat (S.next r D y) x ↔ S.inFlat D x ∧ r.Holds x := by
  rw [S.translate (S.offset_mem r D y m),inFlat,S.intersection r D y m h,mem_inf,
    LinearMap.mem_ker,map_sub,sub_eq_zero,S.offset_ok r D y h]
  rfl

variable [DecidableEq K]

theorem constant (h : pivot (S.encode r) D = none) {x : V} (m : S.inFlat D x) :
    r.form x = r.form (S.val D.center) := by
  have z := S.below D (LinearMap.ker r.form) (empty h)
  exact sub_eq_zero.mp ((map_sub r.form _ _).symm.trans (LinearMap.mem_ker.mp (z m)))

def denotes (R : Option (Flat C)) (x : V) := ∃ E, R = some E ∧ S.inFlat E x

theorem one (x : V) : S.denotes (step S.add (S.encode r) D) x ↔
    S.inFlat D x ∧ r.Holds x := by
  unfold denotes step
  cases l : pivot (S.encode r) D with
  | some y =>
    obtain ⟨m,h⟩ := picked l
    simp only [Option.some.injEq,exists_eq_left']
    exact S.slice r D y m h x
  | none =>
    have w := fun t : S.inFlat D x => S.constant r D l t
    change (∃ E, (if r.form (S.val D.center) = r.rhs then some D else none) = some E ∧ _) ↔ _
    split
    · rename_i e
      simp only [Option.some.injEq,exists_eq_left']
      exact ⟨fun m => ⟨m,(w m).trans e⟩,And.left⟩
    rename_i e
    exact ⟨fun ⟨_,k,_⟩ => (by cases k),fun ⟨m,t⟩ => (e ((w m).symm.trans t)).elim⟩

end Storage

end QIso.Elimination
