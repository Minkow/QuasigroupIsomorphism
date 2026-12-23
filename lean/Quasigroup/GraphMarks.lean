import Quasigroup.ShiftGraph

/-! The graph is colored only when every index is free.
In particular all row positions, including periodic rows, are
retained through a transport call. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Shifts
universe u v w r s t l
variable {G : Type u} [Group G] {A : Type v} [AddCommGroup A]
  {I : Type w} {R : Type r} [AddCommGroup R] {Z : Type s}

def across {J : Type t} (f : I → J) (e : Eight I) : Eight J :=
  (((f e.1.1.1,f e.1.1.2),(f e.1.2.1,f e.1.2.2)),
    ((f e.2.1.1,f e.2.1.2),(f e.2.2.1,f e.2.2.2)))

theorem across_delta {J : Type t} (f : I → J) (v : J → R) (e : Eight I) :
    delta (fun i => v (f i)) e = delta v (across f e) := rfl

namespace Action
variable {P : Action G I A R} {b c : Pattern I R Z} {g : G}

theorem Exact.back (h : P.Exact b c g) : P.Exact c b g⁻¹ := by
  refine ⟨h.1.back,?_⟩
  intro j m
  obtain ⟨i,rfl⟩ := (P.perm g).surjective j
  rw [←Equiv.Perm.mul_apply,←map_mul,inv_mul_cancel,map_one,Equiv.Perm.one_apply,
    h.2 i ((h.1.live i).mp m),add_assoc,←P.compose,inv_mul_cancel,P.zero_offset,
    Pi.zero_apply,add_zero]

def liveMap (h : P.Labels b c g) (x : b.Open) : c.Open :=
  ⟨_,(h.live x.val).mpr x.property⟩

def Mark (P : Action G I A R) (b : Pattern I R Z) (e : P.Axis) :=
  (∃ v : Eight b.Open, across Subtype.val v = e.1.val) ∧ e.2 = delta b.time e.1.val

theorem Exact.forward (h : P.Exact b c g) {e : P.Axis} (m : P.Mark b e) :
    P.Mark c (g • e) := by
  obtain ⟨⟨v,t⟩,a⟩ := m
  change (∃ w : Eight c.Open, across Subtype.val w = mapEight (P.perm g) e.1.val) ∧
    e.2 + delta (P.offset g) e.1.val = delta c.time (mapEight (P.perm g) e.1.val)
  rw [a,←t,←delta_add]
  refine ⟨⟨across (liveMap h.1) v,rfl⟩,?_⟩
  have eq : (fun i : b.Open => (b.time + P.offset g) i.val) =
      (fun i : b.Open => c.time (P.perm g i.val)) :=
    funext fun i => (h.2 i.val i.property).symm
  rw [←across_delta,eq]
  rfl

def Honors (P : Action G I A R) (b c : Pattern I R Z) (g : G) :=
  ∀ e : P.Axis, P.Mark b e ↔ P.Mark c (g • e)

theorem Exact.honors (h : P.Exact b c g) : P.Honors b c g := by
  intro e
  exact ⟨h.forward,fun m => by simpa only [inv_smul_smul] using h.back.forward m⟩

theorem Honors.equation (h : P.Honors b c g) (v : Eight b.Open)
    (rel : delta (fun x : b.Open => P.L x.val) v = 0) :
    delta b.times v + delta (fun x : b.Open => P.offset g x.val) v =
      delta (fun x : b.Open => c.time (P.perm g x.val)) v :=
  ((h (⟨across Subtype.val v,rel⟩,delta b.times v)).mp ⟨⟨v,rfl⟩,rfl⟩).2

end Action
end QIso.Shifts
