import Supplement.Index.Offsets
import Supplement.Outer.Linear

/-!
# Permutation degree in dimension at least five

In the binary case a short action forces every transvection with
the same axis to move the same points. On the other hand, a second
transvection with this axis acts on the regular orbit by an affine
shear whose translation is parallel to that axis. A change of
origin gives a fixed point in the orbit.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Index.Linear
open Module
universe u v w
open Recognition Isometry Submodule
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V] [Finite V]
  {f : Dual K V} {u : V}
variable [Finite K] (hi : 4 < finrank K V)
variable {X : Type w} (ρ : Special K V →* Equiv.Perm X) (two : Nat.card K = 2)
  [Finite X] (short : Nat.card X < 2*(2^(finrank K V - 1)-1))

include short two in
theorem impossible {a : LinearMap.ker f} (na : a ≠ 0) {x : X} (m : ρ (step (weaken hi) a) x ≠ x) :
    False := by
  have lo := kernel_size f
  have k : a.val ≠ 0 := fun e => na (Subtype.ext e)
  obtain ⟨v,hv,n⟩ := room (f := f) (U := K ∙ a.val) (by
    rw [finrank_span_singleton k]; omega)
  obtain ⟨l,q,r⟩ := functional n
  have nl : l ≠ 0 := by intro z; rw [z,LinearMap.zero_apply] at r; exact zero_ne_one r
  have t := q a.val (mem_span_singleton_self _)
  let w : LinearMap.ker l := ⟨a.val,t⟩
  have h := normal_step hi (f := f) (v := w) a.property
  obtain ⟨b,e⟩ := offset hi ρ two short m h
  obtain ⟨c,s⟩ := mem_span_singleton.mp (axis_offset hi ρ two short m t e)
  let y : LinearMap.ker f := (-c) • (⟨v,hv⟩ : LinearMap.ker f)
  have fix : h.onKernel y + b = y := by
    apply Subtype.ext
    change (step (weaken hi) w).val ((-c) • v) + b.val = (-c) • v
    rw [step_apply,map_smul,r,smul_eq_mul,mul_one,neg_smul c w.val,←s]
    change (-c) • v + -(c • a.val) + c • a.val = (-c) • v
    abel
  have moves : ρ (step (weaken hi) a) (ρ (step (weaken hi) y) x) ≠ ρ (step (weaken hi) y) x := by
    intro z
    apply m
    apply (ρ (step (weaken hi) y)).injective
    have comm : Commute (step (weaken hi) y) (step (weaken hi) a) := by
      change step (weaken hi) y * step (weaken hi) a = step (weaken hi) a * step (weaken hi) y
      rw [←step_add,←step_add,add_comm]
    exact (DFunLike.congr_fun (comm.map ρ).eq x).trans z
  have u := common_axis hi ρ two short nl a.property t moves
  exact u ((affine hi ρ h e y).trans (by rw [fix]))

theorem projective_lower (dim : 2 < finrank K V)
    (π : Realization.LinearQuotient K V →* Equiv.Perm X) (faith : Function.Injective π) :
    Nat.card K ^ (finrank K V - 1) ≤ Nat.card X := by
  obtain ⟨v,n⟩ := outside (U := (⊥ : Submodule K V)) (by rw [finrank_bot]; omega)
  obtain ⟨f,_,e⟩ := functional n
  have nf : f ≠ 0 := by intro z; rw [z,LinearMap.zero_apply] at e; exact zero_ne_one e
  let l := QuotientGroup.mk' (Subgroup.center (Special K V))
  apply degree dim (π.comp l) _ nf
  intro g h
  have t : π (l g) = 1 := MonoidHom.mem_ker.mp h
  exact (QuotientGroup.eq_one_iff g).mp (faith (t.trans (map_one _).symm))

include hi in
theorem bounds (faith : ρ.ker ≤ Subgroup.center (Special K V)) :
    Nat.card K ^ (finrank K V - 1) ≤ Nat.card X ∧
    (Nat.card K = 2 → 2*(2^(finrank K V-1)-1) ≤ Nat.card X) := by
  obtain ⟨v,n⟩ := outside (U := (⊥ : Submodule K V)) (by rw [finrank_bot]; omega)
  obtain ⟨f,_,e⟩ := functional n
  have nf : f ≠ 0 := by intro z; rw [z,LinearMap.zero_apply] at e; exact zero_ne_one e
  refine ⟨degree (weaken hi) ρ faith nf,fun z => le_of_not_gt fun s => ?_⟩
  letI : FiniteDimensional K (LinearMap.ker f) := Module.Finite.of_finite
  have lo := kernel_size f
  letI : Nontrivial (LinearMap.ker f) := finrank_pos_iff.mp (by omega : 0 < finrank K (LinearMap.ker f))
  obtain ⟨a,na⟩ := exists_ne (0 : LinearMap.ker f)
  obtain ⟨x,m⟩ := visible (weaken hi) ρ faith nf na
  exact impossible hi ρ z s na m

include hi in
theorem projective_degree (π : Realization.LinearQuotient K V →* Equiv.Perm X)
    (faith : Function.Injective π) :
    Nat.card K ^ (finrank K V - 1) ≤ Nat.card X ∧
    (Nat.card K = 2 → 2*(2^(finrank K V-1)-1) ≤ Nat.card X) := by
  let l := QuotientGroup.mk' (Subgroup.center (Special K V))
  apply bounds hi (π.comp l)
  intro g h
  have e : π (l g) = 1 := MonoidHom.mem_ker.mp h
  exact (QuotientGroup.eq_one_iff g).mp (faith (e.trans (map_one _).symm))

end QIso.Supplement.Index.Linear
