import Supplement.FiniteDensity

/-!
# A cardinality bound for commuting operators

Suppose every operator in a commuting additive group has the same
kernel as its square. Kill the value at one more vector. The common
kernel grows by at least the index lost in the operator group.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Commuting
universe u v w
variable {V : Type u} [AddCommGroup V] {G : Type v} [Group G]

abbrev Ops (V : Type u) [AddCommGroup V] := AddMonoid.End V

variable (H : AddSubgroup (Ops V))

def fixed : Set V := {v | ∀ a ∈ H, a v = 0}

def atZero (v : V) : AddSubgroup (Ops V) where
  carrier := {a | a ∈ H ∧ a v = 0}
  zero_mem' := ⟨H.zero_mem,rfl⟩
  add_mem' {a b} h k := ⟨H.add_mem h.1 k.1,by rw [AddMonoidHom.add_apply,h.2,k.2,add_zero]⟩
  neg_mem' {a} h := ⟨H.neg_mem h.1,by rw [AddMonoidHom.neg_apply,h.2,neg_zero]⟩

def Compatible : Prop := ∀ a ∈ H, ∀ b ∈ H, Commute a b
def Regular : Prop := ∀ a ∈ H, ∀ v : V, a (a v) = 0 → a v = 0

theorem join (h : Compatible H) (v : V) (a : H) (x : fixed H) :
    a.val v + x.val ∈ fixed (atZero H v) := by
  intro b m
  have t : b (a.val v) = a.val (b v) := DFunLike.congr_fun (h b m.1 a.val a.property).eq v
  rw [map_add,t,m.2,map_zero,x.property b m.1,add_zero]

theorem separate (p : Regular H) (v : V) (a b : H) (x y : fixed H)
    (e : a.val v + x.val = b.val v + y.val) :
    a.val - b.val ∈ atZero H v ∧ x = y := by
  have h := H.sub_mem a.property b.property
  have c : (a.val - b.val) v = y.val - x.val := by
    rw [AddMonoidHom.sub_apply,sub_eq_sub_iff_add_eq_add, e,add_comm (b.val v)]
  have d := p _ h v (by
    rw [c]
    rw [map_sub,x.property _ h,y.property _ h,sub_zero])
  exact ⟨⟨h,d⟩,Subtype.ext (sub_eq_zero.mp (c.symm.trans d)).symm⟩

variable [Finite V]
local instance finiteOps : Finite (Ops V) :=
  Finite.of_injective (fun f : Ops V => (f : V → V)) DFunLike.coe_injective

theorem step (h : Compatible H) (p : Regular H) (v : V) :
    Nat.card H * Nat.card (fixed H) ≤ Nat.card (atZero H v) * Nat.card (fixed (atZero H v)) := by
  let f (x : H × fixed H) : fixed (atZero H v) := ⟨_,join H h v x.1 x.2⟩
  choose r hr using fun s : Set.range f => s.property
  let u (x : H × fixed H) : Set.range f := ⟨_,x,rfl⟩
  have t (x : H × fixed H) : x.1.val - (r (u x)).1.val ∈ atZero H v :=
    (separate H p v _ _ _ _ (congrArg Subtype.val (hr (u x)).symm)).1
  let g : H × fixed H → atZero H v × fixed (atZero H v) :=
    fun x => (⟨_,t x⟩,f x)
  rw [←Nat.card_prod,←Nat.card_prod]
  apply Nat.card_le_card_of_injective g
  intro x y e
  have k : f x = f y := congrArg Prod.snd e
  have z : x.1.val - (r (u x)).1.val = y.1.val - (r (u y)).1.val :=
    congrArg Subtype.val (congrArg Prod.fst e)
  rw [show u x = u y from Subtype.ext k] at z
  exact Prod.ext (Subtype.ext (sub_left_inj.mp z))
    (separate H p v _ _ _ _ (congrArg Subtype.val k)).2

theorem charge (H : AddSubgroup (Ops V)) (h : Compatible H) (p : Regular H) :
    Nat.card H * Nat.card (fixed H) ≤ Nat.card V := by
  by_cases t : ∃ a ∈ H, ∃ v, a v ≠ 0
  · obtain ⟨a,m,v,w⟩ := t
    have u : (atZero H v : Set (Ops V)) ⊂ (H : Set (Ops V)) :=
      ⟨fun _ k => k.1,fun k => w (show a ∈ atZero H v from k m).2⟩
    have l := Set.ncard_lt_ncard u
    exact (step H h p v).trans (charge (atZero H v) (fun x b y c => h x b.1 y c.1)
      (fun x b => p x b.1))
  push_neg at t
  haveI : Subsingleton H := ⟨fun a b => Subtype.ext (AddMonoidHom.ext fun v =>
    (t _ a.property v).trans (t _ b.property v).symm)⟩
  rw [Nat.card_unique,one_mul]
  exact Nat.card_le_card_of_injective _ Subtype.val_injective

termination_by (H : Set (Ops V)).ncard
decreasing_by exact l

theorem count (h : Compatible H) (p : Regular H) : Nat.card H ≤ Nat.card V := by
  haveI : Nonempty (fixed H) := ⟨⟨0,fun a _ => map_zero a⟩⟩
  exact (Nat.le_mul_of_pos_right _ Nat.card_pos).trans (charge H h p)

end QIso.Supplement.Commuting
