import Quasigroup.Rebase

/-! A retained coset with a coordinatewise kernel. It is sufficient
to know the kernel as the image of an injection. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Glue.Active
open Subgroup Factors Diagonal Consistency
universe u v w t s r
variable {I : Type u} {K : I → Type v} [∀ i, Group (K i)]
    {J : Type w} {strip : J → Finset I}

variable {G : Type t} [Group G] {H : Type s} [Group H]
    {π : H →* G} {D : Extension K π} {B : Extension.Tests π J} {A : System K strip}

variable {M : I → Type*} [∀ i, Group (M i)] {f : ∀ i, M i →* K i}

structure Restriction (D : Extension K π) (B : Extension.Tests π J) (f : ∀ i, M i →* K i) where
  r : H
  W : Subgroup H
  inj : ∀ i, Function.Injective (f i)
  preserve : ∀ g, (∀ j, B.ok g j) → g ∈ coset r W
  fibers : ∀ x, D.shift x ∈ W ↔ ∃ y, product f y = x

namespace Restriction
variable (s : Restriction D B f)

abbrev base := π.restrict s.W

def smaller : Extension M s.base where
  shift := (D.shift.comp (product f)).codRestrict s.W (fun x => (s.fibers _).mpr ⟨x,rfl⟩)
  inj := by
    intro x y h
    have eq : product f x = product f y := D.inj (congrArg Subtype.val h)
    exact funext fun i => s.inj i (congrFun eq i)
  fiber g := by
    change π g.val = 1 ↔ _
    rw [D.fiber]
    constructor
    · rintro ⟨x,e⟩
      obtain ⟨y,rfl⟩ := (s.fibers x).mp (e.symm ▸ g.property)
      exact ⟨y,Subtype.ext e⟩
    rintro ⟨y,rfl⟩
    exact ⟨product f y,rfl⟩

def child : Extension.Tests s.base J := B.rebase s.W.subtype (fun _ _ h => h) s.r

theorem local_rows (m : Local D B A) : Local s.smaller s.child (A.region f) :=
  m.rebase s.W.subtype (fun _ _ h => h) s.r f (fun _ => rfl)

theorem solutions (g : H) : (∀ j, B.ok g j) ↔ ∃ x : s.W,
    s.r*x.val = g ∧ ∀ j, s.child.ok x j := by
  constructor
  · intro h
    obtain ⟨y,hy,rfl⟩ := mem_coset.mp (s.preserve g h)
    exact ⟨⟨y,hy⟩,rfl,h⟩
  rintro ⟨x,rfl,h⟩
  exact h

theorem empty : (¬∃ g, ∀ j, B.ok g j) ↔ ¬∃ x, ∀ j, s.child.ok x j := by
  simp only [s.solutions,not_exists]
  exact ⟨fun h x => fun t => h _ x ⟨rfl,t⟩, fun h _ x t => h x t.2⟩

end Restriction
end QIso.Glue.Active
