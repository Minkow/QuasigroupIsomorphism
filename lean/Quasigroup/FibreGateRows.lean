import Quasigroup.FibreGateImage

/-! Pass the subgroup and its projection through the stored cover. Each row is tested at a common projected element with an independent preimage in the stabilizer. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FibreGate
open Short Schreier Glue Glue.Family Glue.Active Equiv FibreNode FibreArchive
open FibreAction FibreLink FibrePass
universe u
variable {α O : Type u} [Fintype α] [Group O] {P : Table α} {V : Family P}
    {a k n : ℕ} {b : V.Names → ℝ} {C F : Call V a b O}
set_option maxHeartbeats 3900000
set_option synthInstance.maxSize 20000
set_option synthInstance.maxHeartbeats 370000
variable (A : Display C) (S : List C.H) (p : Source F C) (r : C.H)

def cover : FibreArchive.Cover F.H (Image S) :=
  (p.B.below (groupOf S)).quotient (into S) (table A S).back (right A S)
    (table A S).kernel (kernel A S)

def old := (C.σ.comp C.proj.range.subtype).comp (Image S).subtype

def rows : Rows F (Image S) where
  B := cover A S p
  r := p.shift r
  π := old S
  base x := p.base x.val
  down x y h := by
    change F.B.perm (p.B.incl x.val) = F.B.perm (p.B.incl y.val)
    rw [←p.perm,←p.perm]
    exact C.B.base (congrArg (fun z : Image S => z.val.val) h)

theorem holds (j : V.Strip a) (z : Image S) :
    (rows A S p r).holds j z ↔ ∃ y : groupOf S, into S y = z ∧ C.B.ok (r*y.val) j := by
  constructor
  · rintro ⟨v,h,e⟩
    exact ⟨_,h,(p.below r _ ((p.B.below (groupOf S)).proj v) j).mpr ⟨v,rfl,e⟩⟩
  · rintro ⟨y,t,h⟩
    obtain ⟨v,u,e⟩ := (p.below r _ y j).mp h
    exact ⟨v,(congrArg (into S) u).trans t,e⟩

end QIso.FibreGate

