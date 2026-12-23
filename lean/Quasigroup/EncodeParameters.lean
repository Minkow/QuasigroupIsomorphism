import Quasigroup.ParameterPool

/-! Encoding and uniqueness for the four fixed points, three marked
points and a possibly zero origin, once the contraction is fixed. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Geometry.Parameters
open Finset Prefix Rank FSize Projective
universe u v
variable {X : Type u} {Y : Type v} [DecidableEq Y]
    {R : Rank Y} {h r n : ℕ}

def mark {B : Frame Y} : B.Label → List Y
  | none => []
  | some ⟨d,m⟩ => [d,m.val]

theorem mark_inj (B : Frame Y) : Function.Injective (mark (B := B)) := by
  rintro (_|⟨a,⟨b,h⟩⟩) (_|⟨c,⟨d,q⟩⟩) e <;> simp [mark] at e ⊢
  obtain ⟨rfl,rfl⟩ := e
  exact ⟨rfl,HEq.rfl⟩

variable [Fintype Y] {D : R.Scene h r n} {vy : VeblenYoung.{v}} {wide : 10 ≤ r}

abbrev Choice (D : R.Scene h r n) (vy : VeblenYoung.{v}) (wide : 10 ≤ r) :=
  Σ A : D.Seeds, (A.world vy wide).Letter

def dot (i : Y ↪ X) (D : R.Scene h r n) : D.joint.Dot ↪ Raw X :=
  ⟨fun x => raw i x.repr,(unique i).comp Dot.repr_inj⟩

def head (S : Choice D vy wide) : List D.joint.Dot :=
  S.1.a :: S.1.b :: S.1.c :: mark S.2.val

def pack (i : Y ↪ X) (S : Choice D vy wide) :=
  (S.1.fixed.toList.map (dot i D),(head S).map (dot i D))

theorem inject (i : Y ↪ X) :
    Function.Injective (pack (D := D) (vy := vy) (wide := wide) i) := by
  rintro ⟨A,a⟩ ⟨B,b⟩ e
  have x : A.fixed = B.fixed := series (dot i D) (Prod.mk.inj e).1
  have y := (List.map_injective_iff.mpr (dot i D).injective) (Prod.mk.inj e).2
  simp only [head,List.cons.injEq] at y
  have eq : A = B := by
    cases A
    cases B
    rw [Scene.Seeds.mk.injEq]
    exact ⟨x,y.1,y.2.1,y.2.2.1⟩
  subst B
  have same : a = b := World.Letter.ext (mark_inj _ y.2.2.2)
  rw [same]

variable [Fintype X] [DecidableEq X]

theorem packed (i : Y ↪ X) (S : Choice D vy wide) :
    pack i S ∈ lists (pieces univ h r) 4 ×ˢ lists (pieces univ h r) 5 := by
  have all (L : List D.joint.Dot) (x) (hx : x ∈ L.map (dot i D)) : x ∈ pieces univ h r := by
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp hx
    exact piece i y.repr
  unfold pack
  refine mem_product.mpr ⟨entry ?_ (all _),entry ?_ (all _)⟩
  · simpa using S.1.size
  have e : (mark S.2.val).length ≤ 2 := by cases S.2.val <;> simp [mark]
  simp only [head,List.length_map,List.length_cons]
  omega

end QIso.Geometry.Parameters
