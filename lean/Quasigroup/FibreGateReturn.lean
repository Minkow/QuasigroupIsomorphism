import Quasigroup.FibreGateRows

/-! Project and translate the complete answer. Nonemptiness of the row index set is needed to choose the common projected subgroup element in the forward direction. -/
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

def front := C.proj.rangeRestrict r

theorem one (g : C.proj.range) (j : V.Strip a) :
    (∃ x, C.proj.rangeRestrict x = g ∧ x ∈ coset r (groupOf S) ∧ C.B.ok x j) ↔
    ∃ y : groupOf S, map S y = (front r)⁻¹*g ∧ C.B.ok (r*y.val) j := by
  constructor
  · rintro ⟨x,rfl,h,e⟩
    refine ⟨⟨r⁻¹*x,h⟩,?_,by simpa using e⟩
    change C.proj.rangeRestrict (r⁻¹*x) = _
    rw [map_mul,map_inv,front]
  · rintro ⟨y,h,e⟩
    refine ⟨_,?_,mem_coset.mpr ⟨_,y.property,rfl⟩,e⟩
    change C.proj.rangeRestrict (r*y.val) = _
    rw [map_mul,show C.proj.rangeRestrict y.val = _ from h,front,mul_inv_cancel_left]

theorem equivalent (g : C.proj.range) :
    Target C.B r S g ↔ ∃ x, (rows A S p r).table.covers x ∧ x.val = (front r)⁻¹*g := by
  constructor
  · intro h
    obtain ⟨j⟩ := (inferInstance : Nonempty (V.Strip a))
    obtain ⟨y,e,_⟩ := (one S r g j).mp (h j)
    refine ⟨into S y,?_,e⟩
    rw [Rows.covered]
    intro k
    obtain ⟨z,f,u⟩ := (one S r g k).mp (h k)
    exact (holds A S p r _ _).mpr ⟨z,Subtype.ext (f.trans e.symm),u⟩
  · rintro ⟨x,h,e⟩ j
    obtain ⟨y,w,b⟩ := (holds A S p r _ _).mp ((Rows.covered _ _).mp h j)
    exact (one S r g j).mpr ⟨y,(congrArg (fun t : Image S => t.val) w).trans e,b⟩

def send (s : State (Image S)) := Records.shift (front r) (Sims.push (Image S).subtype s)

theorem correct (s : State (Image S)) (e : (reply s).Correct (rows A S p r).table.covers) :
    (reply (send S r s)).Correct (Target C.B r S) := by
  intro g
  rw [equivalent A S p r g,send,Records.shift_eq,Sims.push_iff]
  exact exists_congr fun x => and_congr_left' (e x)

end QIso.FibreGate

