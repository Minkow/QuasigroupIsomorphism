import Quasigroup.OutlineEquivalence
import Quasigroup.FollowInk

/-! Replace a rectangular compatibility relation by one unary color. The extra bit prevents a false match between an empty row and an empty column. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Outline
open Geometry Glue Finset Equiv
universe u v w t
variable {α β γ V W Y : Type u} [Fintype α] [Fintype β] [Fintype γ]
  {P : Table α} {Q : Table β} {R : Table γ}
variable [Add V] [Add W] [Add Y] {A : Profile P V} {B : Profile Q W} {C : Profile R Y}
  {d : A.Names ≃ B.Names} {g : V ≃+ W}
variable {e : α ≃ β} {b : A.Root ≃ B.Root}
variable {D : Gate A.Root B.Root}
variable {δ : Type v} (c : Follow.Ink δ) (i : α → δ) (j : β → δ)

def sourceTag (x : δ) := (True,{y | c.fit x y})
def targetTag (y : δ) := ((∃ z, c.fit z y),{w | ∃ z, c.fit z y ∧ c.fit z w})

theorem tag_iff (x y : δ) : sourceTag c x = targetTag c y ↔ c.fit x y := by
  unfold sourceTag targetTag
  rw [Prod.mk.injEq]
  constructor
  · rintro ⟨u,t⟩
    obtain ⟨z,h⟩ := u.mp trivial
    change y ∈ {w | c.fit x w}
    rw [t]
    exact ⟨z,h,h⟩
  intro h
  exact ⟨propext (iff_of_true trivial ⟨x,h⟩),Set.ext fun _ =>
    ⟨fun w => ⟨x,h,w⟩,by rintro ⟨z,a,b⟩; exact c.square h a b⟩⟩

abbrev arity (_ : Unit) := 1

def source : Paint α arity (Prop × Set δ) := fun _ x => sourceTag c (i (x 0))
def target : Paint β arity (Prop × Set δ) := fun _ x => targetTag c (j (x 0))

omit [Fintype α] [Fintype β] in
theorem painted (e : α ≃ β) :
    Respects (source c i) (target c j) e Set.univ ↔ ∀ x, c.fit (i x) (j (e x)) :=
  ⟨fun t x => (tag_iff c _ _).mp (t () (fun _ => x) (fun _ => trivial)),
    fun h _ x _ => (tag_iff c _ _).mpr (h (x 0))⟩

def Valid (A : Profile P V) (B : Profile Q W) (D : Gate A.Root B.Root) (e : α ≃ β) :=
  Good A B D e ∧ ∀ x, c.fit (i x) (j (e x))

theorem Plan.allowed (p : Plan A B D) (f : Perm α) :
    p.base.allowed (source c i) Q (target c j) p.origin f ↔
      Valid c i j A B D (f.trans p.origin) := by
  unfold Valid Family.Base.allowed Global
  rw [← and_assoc,p.exact,painted]

end QIso.Outline

