import Quasigroup.StringRecovery

/-! The shift records the position of the canonical rotation
in the source string. All periodic rows receive a separate tag.
There is no condition on their shift. -/
set_option autoImplicit false
namespace QIso.Shifts
universe u v w r s t
variable {R : Type r} [AddCommGroup R] {Z : Type s}

def rotate (F : R → Z) (a : R) (j : R) := F (j+a)

theorem rotate_add (F : R → Z) (a b : R) :
    rotate (rotate F a) b = rotate F (b+a) :=
  funext fun j => congrArg F (add_assoc j b a)

theorem period_iff (F : R → Z) (a : R) :
    Periodic (rotate F a) ↔ Periodic F := by
  constructor
  · rintro ⟨b,h,m⟩
    refine ⟨b,h,fun j => ?_⟩
    have t := m (j-a)
    unfold rotate at t
    rwa [add_right_comm,sub_add_cancel] at t
  rintro ⟨b,h,m⟩
  exact ⟨b,h,fun j => by rw [rotate,rotate,add_right_comm,m]⟩

structure Code (R : Type r) (Z : Type s) [AddCommGroup R] where
  template : (R → Z) → (R → Z)
  shift : (R → Z) → R
  free : (R → Z) → Bool
  hit : ∀ F, Align F (template F) (shift F)
  inv : ∀ F a, template (rotate F a) = template F
  aperiodic : ∀ F, free F = true ↔ ¬ Periodic F

namespace Code
variable (d : Code R Z)

def tag (F : R → Z) := if d.free F then some (d.template F) else none

theorem periodic (F : R → Z) : d.free F = false ↔ Periodic F := by
  rw [←Bool.not_eq_true,d.aperiodic,not_not]

theorem equal_tags {F T : R → Z} (h : d.tag F = d.tag T) : d.free F = d.free T := by
  cases a : d.free F <;> cases b : d.free T <;> simp [tag,a,b] at h ⊢

theorem rotating (F : R → Z) (a : R) : d.tag (rotate F a) = d.tag F := by
  have h : d.free (rotate F a) = d.free F := by
    apply Bool.eq_iff_iff.mpr
    rw [d.aperiodic,d.aperiodic,period_iff]
  rw [tag,tag,h,d.inv]

theorem match_iff (F T : R → Z) (a : R) :
    Compare F (rotate T a) ↔
      d.tag F = d.tag T ∧ (d.free F = true → d.shift T = d.shift F + a) := by
  constructor
  · rintro (rfl|⟨p,q⟩)
    · refine ⟨d.rotating T a,fun h => ?_⟩
      apply unique ((d.aperiodic _).mp h ∘ (period_iff T a).mpr) (d.hit T)
      intro j
      have w := d.hit (rotate T a) j
      rw [d.inv] at w
      rwa [←add_assoc]
    rw [period_iff] at q
    simp [tag,(d.periodic _).mpr p,(d.periodic _).mpr q]
  rintro ⟨e,h⟩
  have f := d.equal_tags e
  cases k : d.free F with
  | false => exact .inr ⟨(d.periodic F).mp k,
      (period_iff T a).mpr ((d.periodic T).mp (f.symm.trans k))⟩
  | true =>
    have m := f.symm.trans k
    simp only [tag,k,m,if_true,Option.some.injEq] at e
    have hit : Align T (d.template F) (d.shift T) := e.symm ▸ d.hit T
    have b := (shifted (d.hit F) hit ((d.aperiodic _).mp m) (e := a)).mpr (h k)
    exact .inl (funext fun j => (b j).symm)

end Code
end QIso.Shifts
