import Quasigroup.FibrePinRows

/-! Project a complete row-family solution and left multiply by the accepted representative. The subset characterized here is inside the prescribed coset, before reattaching the routing condition. -/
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
variable (p : Source F C)

def common (C : Call V a b O) (i : V.Names) (y : C.proj.range) :=
  ∃ x, C.proj.rangeRestrict x = y ∧ At C.D C.B i x

def front := C.proj.rangeRestrict s.r
def target (y : C.proj.range) :=
  y ∈ coset s.front (groupOf s.keys) ∧ common C i y

theorem equivalent (y : C.proj.range) :
    s.target y ↔ ∃ z, (s.rows t A p).table.covers z ∧ s.project A z = s.front⁻¹*y := by
  constructor
  · rintro ⟨h,x,rfl,q⟩
    have e : C.proj.rangeRestrict (s.r⁻¹*x) = s.front⁻¹ * C.proj.rangeRestrict x := by
      rw [map_mul,map_inv]; rfl
    let u : s.part := ⟨s.r⁻¹*x,show C.proj.rangeRestrict _ ∈ groupOf _
      from e.symm ▸ (show s.front⁻¹*C.proj.rangeRestrict x ∈ groupOf s.keys from h)⟩
    refine ⟨s.into A u,(s.all_rows t A p u).mpr ?_,e⟩
    change At _ _ _ (s.r*(s.r⁻¹*x))
    rwa [mul_inv_cancel_left]
  rintro ⟨z,h,v⟩
  obtain ⟨x,rfl⟩ := (s.pair A).rangeRestrict_surjective z
  have e : C.proj.rangeRestrict x.val = s.front⁻¹*y := v
  have q : C.proj.rangeRestrict x.val ∈ groupOf s.keys := x.property
  refine ⟨show s.front⁻¹*y ∈ groupOf s.keys from e ▸ q,s.r*x.val,?_,
    (s.all_rows t A p x).mp h⟩
  rw [map_mul,e,front,mul_inv_cancel_left]

def send (z : State (s.Joint A)) := Records.shift s.front (Sims.push (s.project A) z)

theorem correct (z : State (s.Joint A))
    (h : (reply z).Correct (s.rows t A p).table.covers) :
    (reply (s.send A z)).Correct s.target := by
  intro g
  rw [s.equivalent t A p g,send,Records.shift_eq,Sims.push_iff]
  exact exists_congr fun x => and_congr_left' (h x)

end Cut

end QIso.FibrePin

