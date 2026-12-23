import Quasigroup.FibreArchiveRows

/-! For the base comparison compose the stored cover with the projection onto its actual image. Each edge of the resulting matrix is exactly one translated original row test. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FibreArchive
open Short Schreier Glue Glue.Active Glue.Family
universe u
variable {X Y Z : Type u} [Group X] [Group Y] [Group Z]
set_option maxHeartbeats 3500000
set_option synthInstance.maxSize 19000
variable {α O : Type u} [Fintype α] [Group O] {P : Table α} {V : Family P}
    {a k n : ℕ} {b : V.Names → ℝ} {C D : Call V a b O}
open FibreDrive FibrePass
open Equiv FibreLink
open FibreMeter
variable {T : Type u} (t : Input C T n k) (A : FibreAction.Display C) (p : Source D C)

def basic : Rows D C.proj.range where
  B := image t A p
  r := p.r
  π := C.σ.comp C.proj.range.subtype
  base x := p.base x
  down x y e := by
    change D.B.perm (p.B.incl x) = D.B.perm (p.B.incl y)
    rw [←p.perm,←p.perm]
    exact C.B.base (congrArg Subtype.val e)

theorem basic_ok (i j : V.Strip a) (g : C.proj.range) :
    (seen (C := C) .base).edge i j g ↔ (basic t A p).table.edge i j g := by
  let R := basic t A p
  change (∃ y, C.proj y = g.val ∧ C.B.ok y i ∧ C.B.perm y i = j) ↔
    R.holds i g ∧ R.act g i = j
  constructor
  · rintro ⟨y,e,h,u⟩
    obtain ⟨x,rfl,m⟩ := (p.rows _ _).mp h
    have hg : R.B.proj x = g := Subtype.ext e
    refine ⟨⟨x,hg,m⟩,?_⟩
    rw [←hg,R.apply]
    exact (congrArg (fun z : Perm (V.Strip a) => z i) (p.perm x)).symm.trans u
  rintro ⟨⟨x,rfl,m⟩,e⟩
  rw [R.apply] at e
  exact ⟨p.B.proj x,rfl,(p.rows _ _).mpr ⟨x,rfl,m⟩,
    (congrArg (fun z : Perm (V.Strip a) => z i) (p.perm x)).trans e⟩

end QIso.FibreArchive

