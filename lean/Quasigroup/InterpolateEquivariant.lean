import Quasigroup.InterpolateSlopes

/-! Changing both sets of coordinates transports the final output regardless of the internal orders. -/
set_option autoImplicit false
namespace QIso.Interpolate
open Finset Sampler
universe u v w t
variable {X : Type u} [AddCommGroup X] [DecidableEq X] [Fintype X]
  {Y : Type v} [AddCommGroup Y] [DecidableEq Y] [Fintype Y]
variable {R : X → Finset Y} {b : ℕ} {xs : List X}
variable {U : Type w} [AddCommGroup U] [DecidableEq U] [Fintype U]
  {V : Type t} [AddCommGroup V] [DecidableEq V] [Fintype V]
  {S : U → Finset V} {us : List U} (p : X ≃+ U) (q : Y ≃+ V)

variable (rel : ∀ x y, y ∈ R x ↔ q y ∈ S (p x))

omit [Fintype V] [Fintype Y] [DecidableEq X] [DecidableEq U] in
include rel in
theorem count_equiv {f : X → Y} {g : U → V} (h : ∀ x, q (f x) = g (p x)) :
    (winning R f).card = (winning S g).card := by
  apply card_equiv p.toEquiv
  intro x
  rw [win_iff,win_iff,rel,h]
  rfl

omit [Fintype V] [Fintype Y] [DecidableEq X] [DecidableEq U]
  [Fintype X] [Fintype U] [DecidableEq Y] [DecidableEq V] in
theorem aff_equiv {f : X → Y} {g : U → V} (h : ∀ x, q (f x) = g (p x)) :
    Aff f ↔ Aff g := by
  rw [affine_iff,affine_iff]
  have law (x y : X) :
      f (x+y) + f 0 = f x + f y ↔
        g (p x + p y) + g 0 = g (p x) + g (p y) := by
    rw [← q.injective.eq_iff,map_add,map_add,h,h,h,h,map_add,map_zero]
  constructor
  · intro a u v
    obtain ⟨x,rfl⟩ := p.surjective u
    obtain ⟨y,rfl⟩ := p.surjective v
    exact (law _ _).mp (a _ _)
  exact fun a x y => (law x y).mpr (a _ _)

variable (xall : ∀ x, x ∈ xs) (uall : ∀ u, u ∈ us)
include rel xall uall

theorem table_equiv {f : X → Y} {g : U → V} (h : ∀ x, q (f x) = g (p x)) :
    f ∈ solve b xs R ↔ g ∈ solve b us S := by
  rw [solve_iff xall,solve_iff uall,aff_equiv p q h,count_equiv p q rel h,
    Fintype.card_congr p.toEquiv]

theorem slopes_equiv {L : X →+ Y} {N : U →+ V} (h : ∀ x, q (L x) = N (p x)) :
    L ∈ slopes b xs R ↔ N ∈ slopes b us S := by
  rw [slope_iff xall,slope_iff uall,Fintype.card_congr p.toEquiv]
  have c (y : Y) : (winning R (fun x => L x+y)).card =
      (winning S (fun u => N u+q y)).card :=
    count_equiv p q rel (fun x => (map_add q _ _).trans (congrArg (· + q y) (h x)))
  constructor
  · rintro ⟨y,a⟩
    exact ⟨q y,by rwa [← c]⟩
  rintro ⟨v,a⟩
  obtain ⟨y,rfl⟩ := q.surjective v
  exact ⟨y,by rwa [c]⟩

end QIso.Interpolate

