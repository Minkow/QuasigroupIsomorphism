import Quasigroup.AllReflections

/-! One admissible choice of a line or plane. The admissible
target positions are pairs of vectors. Any one of them suffices
for recursion, even for a negative answer. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Sesqui
open Module
universe u v w l
variable {K : Type u} [Field K] {V : Type v} [AddCommGroup V] [Module K V]
    {W : Type w} [AddCommGroup W] [Module K W]

variable {U : Type l} [AddCommGroup U] [Module K U]
    {B : Form K V} {C : Form K W} {H : U → U → K}

structure Peel (B : Form K V) (C : Form K W) where
  U : Type u
  add : AddCommGroup U
  scalars : Module K U
  finite : Finite U
  large : Nat.card K ≤ Nat.card U
  H : U → U → K
  src : Part B H
  valid : W × W → Prop
  tgt : ∀ t, valid t → Part C H
  covers : Equivalent B C → ∃ t, valid t
  align : ∀ t h, Equivalent B C → ∃ f, B.isometry C f ∧ src.aligns (tgt t h) f

attribute [instance] Peel.add Peel.scalars Peel.finite

namespace Peel
variable (D : Peel B C)
theorem reduce (t : W × W) (h : D.valid t) :
    Equivalent B C ↔ Equivalent D.src.reduced (D.tgt t h).reduced := by
  rw [← D.src.equivalence]
  exact ⟨D.align t h,fun ⟨f,hf,_⟩ => ⟨f,hf⟩⟩

theorem shrink [Finite K] {n : ℕ} (le : Nat.card V ≤ Nat.card K ^ (n+1)) :
    Nat.card D.src.rest ≤ Nat.card K ^ n := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.card_pos (α := K))
  rw [pow_succ',D.src.card] at le
  exact (Nat.mul_le_mul_right _ D.large).trans le
end Peel

namespace Form
variable [Finite K] [Finite W] (field : C.σ = B.σ)

def one (field : C.σ = B.σ) {x : V} (nx : B x x ≠ 0) : Peel B C where
  U := K
  add := inferInstance
  scalars := inferInstance
  finite := inferInstance
  large := le_rfl
  H := lineModel B.σ (B x x)
  src := B.linePart rfl x nx rfl
  valid t := C t.1 t.1 = B x x ∧ (B.outside x ↔ C.outside t.1) ∧ t.2 = 0
  tgt t h := C.linePart field t.1 nx h.1
  covers := by
    rintro ⟨f,hf⟩
    exact ⟨(f x,0),hf x x,tag B hf x,rfl⟩
  align := by
    rintro ⟨y,z⟩ ⟨yy,t,_⟩ ⟨f,hf⟩
    have n : C (f x) (f x) ≠ 0 := (hf x x).symm ▸ nx
    obtain ⟨g,hg,_,e⟩ := C.line n ((hf x x).trans yy.symm) ((tag B hf x).symm.trans t)
    refine ⟨f.trans g,fun a b => ((C.contained hg) _ _).trans (hf a b),?_⟩
    intro a
    rw [line_apply,line_apply,LinearEquiv.trans_apply,map_smul,map_smul,e]

def two (field : C.σ = B.σ) (alt : B.Alternating) {x y : V} (xy : B x y = 1) : Peel B C where
  U := K × K
  add := inferInstance
  scalars := inferInstance
  finite := inferInstance
  large := by rw [Nat.card_prod]; exact Nat.le_mul_of_pos_right _ Nat.card_pos
  H := planeModel B.σ
  src := B.planePart rfl alt x y xy
  valid t := C.Alternating ∧ C t.1 t.2 = 1
  tgt t h := C.planePart field h.1 t.1 t.2 h.2
  covers := by
    rintro ⟨f,hf⟩
    exact ⟨(f x,f y),is_alt B hf alt,(hf x y).trans xy⟩
  align := by
    rintro ⟨a,b⟩ ⟨ac,ab⟩ ⟨f,hf⟩
    obtain ⟨g,hg,ex,ey⟩ := C.hyperbolic ac ((hf x y).trans xy) ab
    refine ⟨f.trans g,fun s t => ((C.contained hg) _ _).trans (hf s t),?_⟩
    intro p
    simp only [plane_apply,LinearEquiv.trans_apply,map_add,map_smul,ex,ey]

end Form
end QIso.Sesqui
