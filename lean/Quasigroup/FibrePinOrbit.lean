import Quasigroup.FibrePinCut

/-! On the orbit under the stabilizer of the coordinate kernel, every point reads the same coordinate. A second quotient of the display is unnecessary. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FibrePin
open Glue Glue.Active FibreAction FibreLink Equiv Short Schreier Finset
universe u
variable {I G H : Type u} [Group G] [Group H] {K : I → Type u} [∀ i, Group (K i)]
    {π : H →* G} (D : Extension K π) (B : Board H)
set_option maxHeartbeats 3300000
set_option synthInstance.maxSize 18000
set_option synthInstance.maxHeartbeats 350000
open Family FibreArchive FibrePass
variable {α O T : Type u} [Fintype α] [Group O] {P : Table α} {V : Family P}
    {a k n : ℕ} {b : V.Names → ℝ} {C F : Call V a b O} {i j : V.Names}
namespace Cut
variable (t : Input C T n k) (A : Display C) (s : Cut C i)

def orbit : s.part →* Perm ↥(s.zone A) where
  toFun x := (A.aux.act x.val).subtypeEquiv (s.zone_iff A x)
  map_one' := by
    apply Equiv.ext
    intro p
    exact Subtype.ext (show A.aux.act (1:C.H) p.val = p.val by rw [map_one,Perm.one_apply])
  map_mul' x y := by
    apply Equiv.ext
    intro p
    apply Subtype.ext
    change A.aux.act (x.val*y.val) p.val = A.aux.act x.val (A.aux.act y.val p.val)
    rw [map_mul,Perm.mul_apply]

theorem detects (y : ↥(s.zone A)) : Reads C.D A.aux i y.val := by
  obtain ⟨x,h⟩ := y.property
  rw [←h]
  exact move (reads A) (s.stable x.val x.property)

def pair : s.part →* C.proj.range × Perm ↥(s.zone A) :=
  (C.proj.rangeRestrict.comp s.part.subtype).prod (s.orbit A)

abbrev Joint := (s.pair A).range
def into := (s.pair A).rangeRestrict
def project : s.Joint A →* C.proj.range := (MonoidHom.fst _ _).comp (s.Joint A).subtype
def action : s.Joint A →* Perm ↥(s.zone A) :=
  (MonoidHom.snd _ _).comp (s.Joint A).subtype

theorem at_into (x : s.part) :
    s.project A (s.into A x) = C.proj.rangeRestrict x.val := rfl

theorem on (x : s.part) (p : ↥(s.zone A)) :
    (s.action A (s.into A x) p).val = A.aux.act x.val p.val := rfl

theorem iff (x : s.part) :
    s.into A x = 1 ↔ ∃ z, C.D.shift z = x.val ∧ z i = 1 := by
  constructor
  · intro e
    have q : C.proj x.val = 1 := congrArg (fun y : s.Joint A => y.val.1.val) e
    obtain ⟨z,h⟩ := (C.D.fiber _).mp q
    let p : ↥(s.zone A) := ⟨point (i := i) A,s.center A⟩
    refine ⟨z,h, (reads A _).mp ?_⟩
    change A.aux.act (C.D.shift z) p.val = p.val
    rw [h,←s.on,e,map_one,Perm.one_apply]
  rintro ⟨z,h,u⟩
  apply Subtype.ext
  refine Prod.ext ?_ ?_
  · exact Subtype.ext (show C.proj x.val = 1 from h ▸ C.D.projected z)
  change s.orbit A x = 1
  apply Equiv.ext
  intro p
  apply Subtype.ext
  change A.aux.act x.val p.val = p.val
  rw [←h]
  exact (s.detects A p z).mpr u

theorem same (x y : s.part) :
    s.into A x = s.into A y ↔ C.D.same i x.val y.val := by
  rw [←inv_mul_eq_one,←map_inv,←map_mul,s.iff]
  exact exists_congr fun t => and_congr_left'
    (show C.D.shift t = x.val⁻¹*y.val ↔ y.val = x.val*C.D.shift t
      from eq_inv_mul_iff_mul_eq.trans eq_comm)

end Cut

end QIso.FibrePin

