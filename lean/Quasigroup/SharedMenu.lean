import Quasigroup.SharedProjection

/-! The same code determines all restricted codes. If the parent graph images agree, two moves with the same target also have the same child target. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Shared
open Finset
universe u v w i j s t a b c
variable {Ω : Type u} {J : Type v} {A : Type w} {B : Type i} {I : Type j}
  {R : Ω → Prop} {D : J → Ω → Prop} {n m k r : ℕ} {f : Ω → A} {g : Ω → B}
open Plot Palette Numbering.Paper
open scoped Forecast Panel
variable {p d T W : ℕ} {η ζ : ℝ}
    {s t s' t' : Shape.{a}} {Z : Type b}
    {e₀ : Move s t} {F : Cell s → Z} {G : Finset (Cell t → Z)}
open Restriction
variable (G : Finset (Cell t → Z)) (F : Cell s → Z) (e₀ : Move s t)
    (N : (Cell t → Z) → List (Chart t)) (g : Chart s)
    (size : ∀ y, (N y).length ≤ fan T)
    (cover : ∀ y ∈ G, ∀ e : Move s t, (∀ x, y (e.act x) = F x) → e.send g ∈ N y)
    {e e' : Move s t}

theorem fan_budget : fan T ≤ 2^per T :=
  (Nat.le_succ _).trans (Restriction.width T)

include size cover in
theorem options :
    Narrow (rel G F) (allowance T s.length) (fun e => e.send g) := by
  rw [down g]
  intro j
  refine ⟨(N j).toFinset,?_,fun e b => List.mem_toFinset.mpr (cover j b.1 e b.2)⟩
  exact (List.toFinset_card_le _).trans ((size j).trans (fan_budget.trans
    (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _))))

include cover in
theorem child_exists (y : Cell t → Z) (m : rel G F y e) :
    active (rel (menu G N e₀ g) (Plot.restrict F g)) (menu {y} N e₀ g)
      (project e₀ e g) := by
  obtain ⟨z,a,b⟩ := includes {y} N e₀ g e y (mem_singleton_self _) m.2 (cover y m.1 e m.2)
  refine ⟨z,a,?_,b⟩
  obtain ⟨u,v,h⟩ := mem_biUnion.mp a
  rw [mem_singleton] at v
  subst u
  exact mem_biUnion.mpr ⟨y,m.1,h⟩

include size cover in
theorem next (v : Same G F e₀ (allowance T s.length) e e') :
    Same (menu G N e₀ g) (Plot.restrict F g) (project e₀ e₀ g)
      (allowance T g.domain.length) (project e₀ e g) (project e₀ e' g) := by
  rw [down g] at v
  refine lower (D := rel G F) (e := e) (t₁ := e') (r := per T)
    (a := fun a => project e₀ a g) (fun y => menu {y} N e₀ g)
    ?_ (fun y _ => child_exists G F e₀ N g cover y) (Coherent.project v g)
  intro y
  exact (menu_cap {y} N e₀ g size).trans (by simpa using (fan_budget (T := T)))

theorem retype_eq {c d : Chart t} {s : Shape} {y : Cell t → Z}
    (u : c = d) (a : c.domain = s) (b : d.domain = s) :
    retype a (Plot.restrict y c) = retype b (Plot.restrict y d) := by
  cases u
  rfl

include cover in
theorem common {y : Cell t → Z} (m : rel G F y e) (m' : rel G F y e')
    (c : e.send g = e'.send g) :
    ∃ z, rel (menu G N e₀ g) (Plot.restrict F g) z (project e₀ e g) ∧
      rel (menu G N e₀ g) (Plot.restrict F g) z (project e₀ e' g) := by
  obtain ⟨l,a⟩ := restriction e₀ e g m.2
  obtain ⟨l',b⟩ := restriction e₀ e' g m'.2
  have eq : retype l (Plot.restrict y (e.send g)) = retype l' (Plot.restrict y (e'.send g)) := by
    exact retype_eq c l l'
  rw [← eq] at b
  have j : retype l (Plot.restrict y (e.send g)) ∈ menu G N e₀ g := by
    refine mem_biUnion.mpr ⟨y,m.1,mem_biUnion.mpr
      ⟨_,List.mem_toFinset.mpr (cover y m.1 e m.2),?_⟩⟩
    rw [rowPool,dif_pos l]
    exact mem_singleton_self _
  exact ⟨_,⟨j,a⟩,j,b⟩

end QIso.Shared

