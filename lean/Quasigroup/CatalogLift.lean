import Quasigroup.CatalogPadding

/-! Lift each child question to the original axes and pool its answers over the possible restrictions of one target. This pays for a path, never for a Cartesian product of siblings. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Catalog
open Finset
universe u v w i j a b c s t
variable {Ω : Type u} {J : Type v} {A : Type w} {B : Type i} {I : Type j}
    {D : J → Ω → Prop} {eval : Ω → A → B} {n m k r : ℕ}
open Fourier Plot Restriction
open scoped Forecast Panel
variable {p d T W : ℕ} {η ζ : ℝ}
    {s t s' t' : Shape.{a}} {Z : Type b}
    {e₀ : Move s t} {F : Cell s → Z} {G : Finset (Cell t → Z)}
open Shared (rel allowance per)
variable (N : (Cell t → Z) → List (Chart t)) (e₀ : Move s t) (g : Chart s)
    (size : ∀ y, (N y).length ≤ fan T)
    (cover : ∀ y ∈ G, ∀ e : Move s t, (∀ x, y (e.act x) = F x) → e.send g ∈ N y)

abbrev Sheet (Z : Type b) (s t : Shape.{a}) :=
  Pool (Cell t → Z) (Request s) (Request t)

abbrev Reader (Z : Type b) (s t : Shape.{a}) (X : Type c) :=
  Program (Cell t → Z) (Request s) (Request t) X

variable (P : Sheet Z g.domain (e₀.send g).domain)

def lift : Sheet Z s t where
  asks := P.asks.image (up g)
  offer y x := (menu {y} N e₀ g).biUnion fun z =>
    (P.offer z (down g x)).image (up (e₀.send g))

theorem lift_length : (lift N e₀ g P).asks.card ≤ P.asks.card := card_image_le

include size cover in
theorem lift_good (u : Good (rel (menu G N e₀ g) (Plot.restrict F g))
    answer (allowance T g.domain.length) P) :
    Good (rel G F) answer (allowance T s.length) (lift N e₀ g P) := by
  intro y x v
  obtain ⟨L,l,rfl⟩ := mem_image.mp v
  simp only [lift,round_trip]
  constructor
  · refine (card_biUnion_le_card_mul _ _ (2^allowance T g.domain.length)
      (fun z _ => card_image_le.trans (u z L l).1)).trans ?_
    have b := menu_cap {y} N e₀ g size
    rw [card_singleton,one_mul] at b
    rw [Shared.down g,pow_add]
    exact Nat.mul_le_mul_right _ (b.trans Shared.fan_budget)
  intro e h
  obtain ⟨z,m,a⟩ := Shared.child_exists G F e₀ N g cover y h
  exact mem_biUnion.mpr ⟨z,m,mem_image.mpr ⟨_,(u z L l).2 _ a,(upward e₀ e g L).symm⟩⟩

def reduce (a : Request s → Request t) :=
  fun L => down (e₀.send g) (a (up g L))

theorem lower {a : Request s → Request t} {e : Move s t}
    (u : Agrees (lift N e₀ g P) a (answer e)) :
    Agrees P (reduce e₀ g a) (answer (project e₀ e g)) := by
  intro L v
  rw [reduce,u _ (mem_image.mpr ⟨_,v,rfl⟩),upward e₀ e g,round_trip]

end QIso.Catalog

