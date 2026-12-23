import Quasigroup.FibreArchiveSource

/-! The upper child composes projections. The finer child is a restriction of the parent above the whole upper answer, translated by its lifted representative. -/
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
namespace Source
variable (p : Source D C)

variable (s : C.Split) (l : BatchProbe.Lift s)

def coarse : Source D s.top where
  B := p.B.quotient s.q l.pick l.valid (extra C) (kernel s)
  r := p.r
  rows y j := by
    constructor
    · rintro ⟨x,h,m⟩
      obtain ⟨u,rfl,e⟩ := (p.rows _ _).mp m
      exact ⟨u,h,e⟩
    rintro ⟨u,h,e⟩
    exact ⟨p.B.proj u,h,(p.rows _ _).mpr ⟨u,rfl,e⟩⟩
  perm x := (s.L.rowPerm_apply C.B _).trans (p.perm x)
  base x := (congrArg C.σ (s.L.base_eq _)).trans (p.base x)

def fine (y : C.H) (h : s.top.ok (s.q y)) : Source D (s.bottom y h) where
  B := p.B.below (s.L.preimage C.B)
  r := p.shift y
  rows := p.below y (s.L.preimage C.B)
  perm x := p.perm x.val
  base x := (congrArg C.σ (s.L.base_eq (p.B.proj x.val))).trans (p.base x.val)

theorem coarse_length :
    (p.coarse s l).B.keys.length = (extra C).length + p.B.keys.length :=
  p.B.quotient_length s.q l.pick l.valid (extra C) (kernel s)

theorem fine_length (y : C.H) (h : s.top.ok (s.q y)) :
    (p.fine s y h).B.keys.length = p.B.keys.length := p.B.below_length _

end Source

end QIso.FibreArchive

