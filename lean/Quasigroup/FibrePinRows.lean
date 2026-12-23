import Quasigroup.FibrePinView

/-! A fixed joint element pins the same coordinate value in every row. A row may still choose all other entries independently. This is exactly the quantified unary condition. -/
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

theorem matchesAt (x y : s.part) :
    s.into A x = s.into A y ↔ C.D.same i (s.r*x.val) (s.r*y.val) := by
  rw [s.same,Extension.same,Extension.same]
  exact exists_congr fun z => and_congr_left' (by rw [mul_assoc,mul_right_inj])

theorem part_of_same (x : s.part) (h : C.H) (e : C.D.same i (s.r*x.val) h) :
    s.r⁻¹*h ∈ s.part := by
  have f : C.proj.rangeRestrict (s.r⁻¹*h) = C.proj.rangeRestrict x.val := by
    apply Subtype.ext
    change C.proj (s.r⁻¹*h) = C.proj x.val
    rw [map_mul,map_inv,←C.D.same_base e,map_mul,inv_mul_cancel_left]
  change C.proj.rangeRestrict _ ∈ groupOf s.keys
  rw [f]
  exact x.property

theorem one (x : s.part) (J : V.Strip a) :
    (s.rows t A p).holds J (s.into A x) ↔
      ∃ h, C.B.ok h J ∧ C.D.same i (s.r*x.val) h := by
  constructor
  · rintro ⟨v,u,h⟩
    let y := (p.B.below s.part).proj v
    exact ⟨_, (p.below s.r s.part y J).mpr ⟨v,rfl,h⟩,(s.matchesAt A x y).mp u.symm⟩
  rintro ⟨h,u,e⟩
  let y : s.part := ⟨_,s.part_of_same x h e⟩
  have v : s.r*y.val = h := mul_inv_cancel_left _ _
  obtain ⟨z,q,f⟩ := (p.below s.r s.part y J).mp (by rwa [v])
  have p' : s.into A x = s.into A y := (s.matchesAt A _ _).mpr (by rwa [v])
  exact ⟨z,(congrArg (s.into A) q).trans p'.symm,f⟩

theorem all_rows (x : s.part) :
    (s.rows t A p).table.covers (s.into A x) ↔ At C.D C.B i (s.r*x.val) := by
  rw [Rows.covered]
  exact forall_congr' (s.one t A p x)

end Cut

end QIso.FibrePin

