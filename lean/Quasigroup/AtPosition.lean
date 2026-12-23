import Quasigroup.LiftAction

/-! Endpoint labels represented by lifts. Equality of labels is
equality modulo the kernel omitting that endpoint. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Glue.Active.Extension
open Subgroup Diagonal Equiv
universe u v w t s r
variable {I : Type u} {T : I → Type v} [∀ i, Group (T i)]
    {G : Type t} [Group G] {H : Type s} [Group H]
    {π : H →* G} (D : Extension T π)

def same (i : I) (g h : H) : Prop := ∃ x, h = g*D.shift x ∧ x i = 1

theorem same_base {i : I} {g h : H} (e : D.same i g h) : π g = π h := by
  obtain ⟨x,rfl,_⟩ := e
  rw [map_mul,D.projected,mul_one]

theorem same_iff (i : I) (g : H) (x y : ∀ i, T i) :
    D.same i (g*D.shift x) (g*D.shift y) ↔ x i = y i := by
  constructor
  · rintro ⟨z,e,one⟩
    rw [mul_assoc,← map_mul] at e
    rw [D.inj (mul_left_cancel e),Pi.mul_apply,one,mul_one]
  intro e
  exact ⟨x⁻¹*y,by rw [map_mul,map_inv]; group,
    by rw [Pi.mul_apply,Pi.inv_apply,e,inv_mul_cancel]⟩

theorem adjust (g h : H) : π g = π h ↔ ∃ x, h = g*D.shift x := by
  constructor
  · intro e
    obtain ⟨z,hz⟩ := (D.fiber (g⁻¹*h)).mp (by rw [map_mul,map_inv,e,inv_mul_cancel])
    exact ⟨z,by rw [hz,mul_inv_cancel_left]⟩
  rintro ⟨z,rfl⟩
  rw [map_mul,D.projected,mul_one]

variable [Fintype I] [∀ i, IsSimpleGroup (T i)] (na : ∀ i, Nonabelian (T i))
    {i : I} {g h a b : H}

theorem same_mul (l : D.same i g a) (r : D.same (D.move na g i) h b) :
    D.same i (h*g) (b*a) := by
  obtain ⟨x,rfl,hx⟩ := l
  obtain ⟨y,rfl,hy⟩ := r
  refine ⟨D.byLift g⁻¹ y * x,by rw [map_mul,D.conjugate]; group,?_⟩
  have e := (D.track na g⁻¹ y (D.move na g i)).mpr hy
  rw [map_inv,Perm.inv_apply_self] at e
  rw [Pi.mul_apply,e,hx,one_mul]

theorem same_inv (l : D.same i g a) :
    D.same (D.move na g i) g⁻¹ a⁻¹ := by
  obtain ⟨x,rfl,hx⟩ := l
  exact ⟨D.byLift g x⁻¹,by rw [D.conjugate,map_inv]; group,
    (D.track na _ _ _).mpr (by rw [Pi.inv_apply,hx,inv_one])⟩

end QIso.Glue.Active.Extension
