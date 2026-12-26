import Supplement.Recognition.PointAction

/-!
# Unipotent groups associated to a two-step flag

We use the same construction for an ordinary line and for a line in
its perpendicular. The exponent divides the square of the characteristic.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Recognition
open Module Submodule Polar Isometry
universe u v w
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
  {T : Subgroup (V ≃ₗ[K] V)} {A : Subgroup T} {L U : Submodule K V}

def Drops (g : T) (X Y : Submodule K V) := ∀ x ∈ X, g.val x - x ∈ Y

namespace Drops
variable {g h : T} {X Y : Submodule K V}

theorem hold (e : Y ≤ X) (a : Drops g X Y) (x : V) (m : x ∈ X) : g.val x ∈ X :=
  sub_add_cancel (g.val x) x ▸ X.add_mem (e (a x m)) m

theorem prod (e : Y ≤ X) (a : Drops g X Y) (b : Drops h X Y) : Drops (g*h) X Y := by
  intro x m
  change g.val (h.val x) - x ∈ Y
  rw [←sub_add_sub_cancel (g.val (h.val x)) (h.val x) x]
  exact Y.add_mem (a _ (b.hold e x m)) (b x m)

theorem back (a : Drops g X Y) (i : ∀ x ∈ X, g.val.symm x ∈ X) : Drops g⁻¹ X Y := by
  intro x m
  have h := a _ (i x m)
  rw [g.val.apply_symm_apply] at h
  exact (neg_sub x (g.val.symm x)) ▸ Y.neg_mem h

theorem pre (a : Drops g ⊤ U) (x : V) (m : x ∈ U) : g.val.symm x ∈ U := by
  have h := a (g.val.symm x) trivial
  rw [g.val.apply_symm_apply] at h
  simpa only [sub_sub_cancel] using U.sub_mem m h

theorem conj (a : Drops h X Y) (m : g ∈ A) (u : Preserves A X) (v : Preserves A Y) :
    Drops (g*h*g⁻¹) X Y := by
  intro x hx
  have i : g.val.symm x ∈ X := u _ (A.inv_mem m) _ hx
  have k := v _ m _ (a _ i)
  rw [map_sub,g.val.apply_symm_apply] at k
  exact k

theorem power (p : ℕ) [CharP K p] (a : Drops g X Y) (b : Drops g Y ⊥) :
    Drops (g^p) X ⊥ := by
  intro x m
  have k := b _ (a x m)
  rw [mem_bot,sub_eq_zero] at k
  have h (n : ℕ) : (g^n).val x = n • (g.val x - x) + x := by
    induction n with
    | zero => rw [pow_zero,zero_smul,zero_add]; rfl
    | succ n ih =>
      rw [pow_succ']
      change g.val ((g^n).val x) = _
      rw [ih,map_add,map_nsmul,k,add_smul,one_smul,add_assoc,sub_add_cancel]
  rw [mem_bot,sub_eq_zero,h,←Nat.cast_smul_eq_nsmul K,CharP.cast_eq_zero K p,zero_smul,zero_add]

end Drops

def flagGroup (T : Subgroup (V ≃ₗ[K] V)) (e : L ≤ U) : Subgroup T where
  carrier := {g | Drops g ⊤ U ∧ Drops g U L ∧ Drops g L ⊥}
  one_mem' := by
    have d (X Y : Submodule K V) : Drops (1 : T) X Y :=
      fun x _ => (sub_self x).symm ▸ Y.zero_mem
    exact ⟨d _ _,d _ _,d _ _⟩
  mul_mem' {g h} a b := ⟨a.1.prod le_top b.1,a.2.1.prod e b.2.1,a.2.2.prod bot_le b.2.2⟩
  inv_mem' {g} a := by
    refine ⟨a.1.back (fun _ _ => trivial),a.2.1.back a.1.pre,a.2.2.back ?_⟩
    intro x m
    have t := a.2.2 x m
    rw [mem_bot,sub_eq_zero] at t
    rwa [g.val.symm_apply_eq.mpr t.symm]

theorem flag_normal (e : L ≤ U) (l : Preserves A L) (u : Preserves A U) :
    Normalizes A (flagGroup T e) := by
  intro g m h k
  exact ⟨k.1.conj m (fun _ _ _ _ => trivial) u,k.2.1.conj m u l,
    k.2.2.conj m l (fun t _ x n => by rw [mem_bot] at n ⊢; rw [n,map_zero])⟩

theorem flag_p (p : ℕ) [CharP K p] (e : L ≤ U) : IsPGroup p (flagGroup T e) := by
  intro g
  refine ⟨2,Subtype.ext (Subtype.ext (LinearEquiv.ext fun x => ?_))⟩
  have a := g.property.2.1.power p g.property.2.2
  have b := ((g^p).property.1.power p a) x trivial
  rw [mem_bot,sub_eq_zero] at b
  rw [pow_two,pow_mul]
  exact b

namespace Cover
variable {G : Type u} [Group G] {P : V → Prop} (C : Cover T G) (h : Admits T P)
   (X : Point K P)

theorem holds_line : Preserves ((stab (C.act h) X).comap C.π) X.line := by
  intro g m x hx
  have t := C.act_mem h g hx
  rw [show C.act h (C.π g) X = X from m] at t
  exact t

theorem flag_local [Finite G] (p : ℕ) [CharP K p] (e : X.line ≤ U)
    (st : Preserves ((stab (C.act h) X).comap C.π) U) (large : 2 < Nat.card (flagGroup T e)) :
    Local p (stab (C.act h) X) := by
  refine local_of_subgroup C.π C.onto _ (flag_p p e) large
    (flag_normal e (C.holds_line h X) st) ?_
  intro g m b
  obtain ⟨c,s⟩ := C.scalar g b
  have k := m.2.2 _ X.mem
  rw [mem_bot,sub_eq_zero,s] at k
  have one : c = 1 := smul_left_injective K X.nz (k.trans (one_smul _ _).symm)
  exact Subtype.ext (LinearEquiv.ext fun x => by rw [s,one,one_smul]; rfl)

end Cover

theorem three {X : Type u} [Finite X] {x y z : X} (a : x ≠ y) (b : x ≠ z) (c : y ≠ z) :
    2 < Nat.card X := by
  have e := Set.ncard_le_card (insert x ({y,z} : Set X))
  rw [Set.ncard_insert_of_notMem (by simp [a,b]),Set.ncard_pair c] at e
  exact e

end QIso.Supplement.Recognition
