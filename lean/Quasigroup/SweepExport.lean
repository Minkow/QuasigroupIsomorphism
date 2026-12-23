import Quasigroup.SweepPadding

/-! Map the listed generators through the induced permutation action and translate by the padded representative. No lifting of arbitrary subgroup elements is performed. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Sweep
open Short Schreier Glue Equiv Finset
universe u v w t
variable {G : Type u} [Group G] {X : Type v} {Y : Type w}
  {r : G} {L : List G} {s : State G}
open Grow
variable {α : Type u} [Fintype α] {A B : Set α}
  {P Q : Table α} {f : Perm α}
open Geometry Follow
variable {S T : Finset α} {H : Stage P} {K : Stage Q}
namespace Motion
variable (F : Motion (some (r,L)) ↥S ↥T)

def display : groupOf L →* Perm α := (Padding.push S).comp F.slope

theorem display_iff (g : groupOf L) (f : Perm α) :
    Padding.over F.front * F.display g = f ↔
    (∀ x : ↥S, (F.act (r*g.val) (move r g) x).val = f x.val) ∧
      ∀ x ∉ S, f x = anchor S T x := by
  have i (x : ↥S) :
      (Padding.over F.front * F.display g) x.val = (F.act (r*g.val) (move r g) x).val := by
    rw [Perm.mul_apply,display,MonoidHom.comp_apply,Padding.inside,
      Padding.inside_eq,F.slope_act]
  have o (x : α) (h : x ∉ S) :
      (Padding.over F.front * F.display g) x = anchor S T x := by
    rw [Perm.mul_apply,display,MonoidHom.comp_apply,Padding.outside _ _ h,Padding.off _ _ h]
  constructor
  · rintro rfl
    exact ⟨fun x => (i x).symm,o⟩
  rintro ⟨a,b⟩
  ext x
  by_cases h : x ∈ S
  · exact (i ⟨x,h⟩).trans (a ⟨x,h⟩)
  exact (o _ h).trans (b _ h).symm

def write {s : State G} (D : Motion s ↥S ↥T) : State (Perm α) :=
  match s,D with
  | none,_ => none
  | some (_,L),A => some (Padding.over A.front,(internal L).map A.display)

theorem write_iff (D : Motion s ↥S ↥T) (f : Perm α) : Has D.write f ↔
    (∃ g, ∃ h : Has s g, ∀ x : ↥S, (D.act g h x).val = f x.val) ∧
      ∀ x ∉ S, f x = anchor S T x := by
  cases s with
  | none => exact ⟨False.elim,fun ⟨⟨_,h,_⟩,_⟩ => h⟩
  | some v =>
    obtain ⟨r,L⟩ := v
    change f ∈ coset (Padding.over D.front) (groupOf ((internal L).map D.display)) ↔ _
    rw [Sims.project,internal_all,mem_coset]
    constructor
    · rintro ⟨_,⟨x,_,rfl⟩,e⟩
      obtain ⟨i,o⟩ := (D.display_iff x f).mp e
      exact ⟨⟨_,_,i⟩,o⟩
    rintro ⟨⟨g,h,t⟩,o⟩
    obtain ⟨k,u,rfl⟩ := mem_coset.mp (show g ∈ coset r (groupOf L) from h)
    exact ⟨_,⟨⟨k,u⟩,Subgroup.mem_top _,rfl⟩,(D.display_iff _ _).mpr ⟨t,o⟩⟩

end Motion

end QIso.Sweep

