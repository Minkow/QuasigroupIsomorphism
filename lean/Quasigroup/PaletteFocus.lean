import Quasigroup.PaletteUnary

/-! A focus specifies the unary slot. The names are exactly the earlier inputs fixed by restriction. Colors of the unary table are finite sets with no multiplicities. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Palette
open Finset Plot
universe u v w i j z
variable {s t : Shape.{u}} {B C : Block.{u}} {Y : Type v} [DecidableEq Y]
  {K r W l d : ℕ}

def slice (f : Cell (B::s) → Y) (x : B.V) (y : Cell s) := f (join y x)

def ranges (f : Cell (B::s) → Y) (x : B.V) := observed (slice f x)

omit [DecidableEq Y] in
theorem through (f : Cell (B::s) → Y) (u : Cell (B::s)) :
    f u = slice f (along s B u).2 (along s B u).1 := rfl

theorem union (f : Cell (B::s) → Y) :
    observed f = (observed (ranges f)).biUnion id := by
  ext y
  simp only [observed,mem_image,mem_univ,true_and,mem_biUnion,id_eq]
  constructor
  · rintro ⟨u,rfl⟩
    exact ⟨_,⟨(along s B u).2,rfl⟩,mem_image.mpr ⟨(along s B u).1,mem_univ _,rfl⟩⟩
  rintro ⟨_,⟨x,rfl⟩,m⟩
  obtain ⟨w,_,rfl⟩ := mem_image.mp m
  exact ⟨join w x,rfl⟩

theorem multiply (f : Cell (B::s) → Y) (a : (observed (ranges f)).card ≤ K)
    (b : ∀ x, (observed (slice f x)).card ≤ r) : (observed f).card ≤ K*r := by
  rw [union]
  refine (card_biUnion_le_card_mul _ _ r ?_).trans (Nat.mul_le_mul_right _ a)
  intro S m
  obtain ⟨x,_,rfl⟩ := mem_image.mp m
  exact b x

inductive Focus : Shape.{u} → Type (u+1) where
  | here {B : Block.{u}} {s : Shape.{u}} : Focus (B::s)
  | next {B : Block.{u}} {s : Shape.{u}} : Focus s → Focus (B::s)

namespace Focus

def depth : {s : Shape.{u}} → Focus s → ℕ
  | _, .here => 0
  | _, .next p => p.depth+1

def axis : {s : Shape.{u}} → Focus s → Block.{u}
  | _, @here B _ => B
  | _, .next p => p.axis

def Names : {s : Shape.{u}} → Focus s → Type u
  | _, .here => PUnit
  | _, @next B _ p => B.V × p.Names

instance finite : {s : Shape.{u}} → (p : Focus s) → Fintype p.Names
  | _, .here => inferInstanceAs (Fintype PUnit)
  | _, @next B _ p =>
    letI := finite p
    inferInstanceAs (Fintype (B.V × p.Names))

def table : {s : Shape.{u}} → (p : Focus s) → (Cell s → Y) → p.Names → p.axis.V → Finset Y
  | _, .here, f, _ => ranges f
  | _, .next p, f, x => p.table (slice f x.1) x.2

def read (p : Focus s) (f : Cell s → Y) (x : p.Names) (D : Finset (Finset Y)) :=
  pull (p.table f x) D

theorem depth_lt (p : Focus s) : p.depth < s.length := by
  induction p with
  | here => simp [depth]
  | next _ h => simpa [depth] using h

theorem inside (p : Focus s) : p.axis ∈ s := by
  induction p with
  | here => exact List.mem_cons_self
  | next _ h => exact List.mem_cons_of_mem _ h

end Focus

end QIso.Palette

