import Quasigroup.AffineCalls

/-! A congruence on the current coset gives a genuine cocycle on
the current subgroup with coefficients in the next factor. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Gluing.Calls
open Short Glue Schreier Tensor
universe u v w r
variable {G : Type u} [Group G] {M : Type v} [AddCommGroup M]
  [DistribMulAction G M] {A B : G → Prop} {n b : ℕ}

variable {D E : AddSubgroup M} (h : InvariantUnder G D) (k : InvariantUnder G E)
  (P : Patch G M) (w : M)

def project (D E : AddSubgroup M) : E →+ Section.Layer D E :=
  QuotientAddGroup.mk' (D.comap E.subtype)

theorem project_act (g : G) (x : E) :
    letI := Section.subAction k
    letI := Section.layerAct h k
    g • project D E x = project D E (g • x) := by
  letI := Section.subAction k
  exact ((Section.neutral G E).bySpace (Section.inside h k)).project g x

theorem project_eq (x y : E) : project D E x = project D E y ↔ x.val - y.val ∈ D :=
  QuotientAddGroup.eq_iff_sub_mem

variable (u : G) (S : List G) (within : ∀ x : groupOf S, P.error (u*x.val) - w ∈ E)

include within in
theorem at_origin : P.error u - w ∈ E := by
  simpa only [Subgroup.coe_one,mul_one] using within 1

include k within in
theorem lies (x : groupOf S) : P.error x.val ∈ E := by
  have e : P.error (u*x.val) - P.error u ∈ E := by
    simpa only [sub_sub_sub_cancel_right] using
      E.sub_mem (within x) (at_origin P w u S within)
  have t := (P.offset k _ _).mpr e
  rw [inv_mul_cancel_left] at t
  exact t

def localized : letI := Section.layerAct h k; Patch (groupOf S) (Section.Layer D E) := by
  letI := Section.subAction k
  letI := Section.layerAct h k
  let f := fun x : groupOf S => (⟨P.error x.val,lies k P w u S within x⟩ : E)
  refine Patch.fromFunction (fun x => project D E (f x)) ?_
  intro x y
  have eq : f (x*y) = f x + x.val • f y := Subtype.ext (P.cocycle x.val y.val)
  change project D E (f (x*y)) = _
  rw [eq,map_add,←project_act h k]
  rfl

def target : E :=
  ⟨P.reset u w,k u⁻¹ _ (by simpa only [neg_sub] using E.neg_mem (at_origin P w u S within))⟩

theorem localized_eq (x : groupOf S) :
    letI := Section.layerAct h k
    (localized h k P w u S within).error x = project D E (target k P w u S within) ↔
      P.error (u*x.val) - w ∈ D := by
  letI := Section.layerAct h k
  unfold localized
  rw [Patch.fromFunction_value,project_eq,P.reset_identity]
  exact ⟨h u _,fun a => by simpa only [inv_smul_smul] using h u⁻¹ _ a⟩

variable [Finite G]

def next (solver : letI := Section.layerAct h k; Solver G (Section.Layer D E))
    (d : Result A n) (prev : ∀ g, A g → P.error g - w ∈ E) :
    Result (fun g => A g ∧ P.error g - w ∈ D) (n+1) := by
  letI := Section.layerAct h k
  refine d.once (B := fun g => P.error g - w ∈ D) ?_
  intro r T ok
  have a (x : groupOf T) : P.error (r*x.val) - w ∈ E :=
    prev _ ((ok _).mpr (by rw [inv_mul_cancel_left]; exact x.property))
  let o := solver T (localized h k P w r T a) (project D E (target k P w r T a))
  exact ⟨o.val,fun x => (localized_eq h k P w r T a x).symm.trans
    (o.property.1 x),o.property.2⟩

end QIso.Gluing.Calls
