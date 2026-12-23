import Quasigroup.FibreNodeAction

/-! The endpoint permutations form a genuine action. Inside the kernel the action on a label is simultaneous inner conjugation, in the indicated order. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FibreNode
open Consistency Glue Glue.Active Equiv
universe u
variable {I G H J X : Type u} [Group G] [Group H] {T : I → Type u} [∀ i, Group (T i)]
    {π : H →* G} {D : Extension T π} (B : Extension.Tests π J)
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 17000
variable [Fintype I] [∀ i, IsSimpleGroup (T i)] (na : ∀ i, Diagonal.Nonabelian (T i))

theorem act_one (z : Label T) : act D na 1 z = z := by
  apply faithful
  rw [transport,map_one,map_one,Perm.one_apply,MulAut.one_apply,MulAut.one_apply]

theorem act_mul (g h : H) (z : Label T) :
    act D na (g*h) z = act D na g (act D na h z) := by
  apply faithful
  rw [transport,transport,transport,map_mul,map_mul]
  rfl

def action (D : Extension T π) (na : ∀ i, Diagonal.Nonabelian (T i)) : H →* Perm (Label T) where
  toFun g :=
    { toFun := act D na g
      invFun := act D na g⁻¹
      left_inv := fun _ => by rw [←act_mul,inv_mul_cancel,act_one]
      right_inv := fun _ => by rw [←act_mul,mul_inv_cancel,act_one] }
  map_one' := Equiv.ext (act_one na)
  map_mul' g h := Equiv.ext (act_mul na g h)

theorem shifted (i : I) (a b : T i) (x : ∀ i, T i) :
    action D na (D.shift x) ⟨i,a,b⟩ = ⟨i,MulAut.conj (x i) a,MulAut.conj (x i) b⟩ := by
  have v (p : T i) : MulAut.conj x (Pi.mulSingle i p) =
      Pi.mulSingle i (MulAut.conj (x i) p) := by
    funext j
    by_cases e : j = i
    · subst j
      simp [MulAut.conj_apply]
    simp [MulAut.conj_apply,e]
  apply faithful
  change code (act D na _ _) = _
  rw [transport,D.move_shift,D.by_shift,code,code,Perm.one_apply,v,v]

end QIso.FibreNode

