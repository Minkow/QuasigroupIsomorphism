import Quasigroup.MovingLists

/-! The initial homogeneous row groups obtained from the tables.
Coordinates outside the row are discarded by taking an image. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Glue.Family
open Active Equiv Finset
universe u v w t s r
variable {α : Type u} [Fintype α] {P : Table α} {V : Family P} {a : ℕ}
    {G : Type v} [Group G] {H : Type w} [Group H] {π : H →* G}
    {K : V.Names → Type t} [∀ i, Group (K i)] {D : Extension K π}

namespace PointAction
variable (W : PointAction D)

variable {β : Type s} {Q : Table β} {σ : Type r} {τ : Type*} {arity : σ → ℕ}
    (c : Paint α arity τ) (d : Paint β arity τ) (e : α ≃ β)

def pure (j : V.Strip a) : Subgroup (∀ i, K i) :=
  letI : Nonempty α := ⟨V.H.present.choose⟩
  (Test.fixing P c (V.row j.val)).comap (W.perm.comp D.shift)

theorem pure_iff (j : V.Strip a) (x : ∀ i, K i) :
    x ∈ W.pure c j ↔ Test P P c c (W.perm (D.shift x)) (V.row j.val) :=
  ⟨fun h => h.2,fun h => ⟨W.stable x j,h⟩⟩

def rows (a : ℕ) : V.Groups a K where
  rows j := (W.pure c j).map (Active.read K j.val)

variable [Subsingleton (K V.zero)]

theorem row_iff (j : V.Strip a) (x : ∀ i, K i) :
    Active.read K j.val x ∈ (W.rows c a).rows j ↔
    Test P P c c (W.perm (D.shift x)) (V.row j.val) := by
  constructor
  · rintro ⟨y,hy,eq⟩
    exact ((W.pure_iff c j y).mp hy).congr (W.same_row eq)
  intro h
  exact ⟨x,(W.pure_iff c j x).mpr h,rfl⟩

def actions (a : ℕ) : Actions (W.rows c a) where
  perm := W.onBatch
  faithful := W.faithful
  restrict := by
    rintro j _ ⟨x,hx,rfl⟩
    obtain ⟨f,t,ag,_⟩ := (W.pure_iff c j x).mp hx
    rw [W.stable] at t
    refine ⟨f,t,fun y hy => (ag (V.old _ hy)).trans (W.old x hy),?_⟩
    intro i z
    have hz : z.val ∈ V.row j.val := Or.inr (z.property.symm ▸ i.property)
    exact (ag hz).trans (W.shifts x i.val z)

theorem initial (a : ℕ) : Local D (W.tests c d e Q a) (W.rows c a) := by
  haveI : Nonempty α := ⟨V.H.present.choose⟩
  intro g j h x
  rw [W.row_iff]
  change Test P Q c d ((W.perm (g*D.shift x)).trans e) (V.row j.val) ↔ _
  rw [map_mul]
  exact Test.difference (e := (W.perm g).trans e) h (W.stable x j)

end PointAction
end QIso.Glue.Family
