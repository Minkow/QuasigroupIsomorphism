import Quasigroup.SourceTests

/-! The data left by the row projections, including an actual subgroup
on the coordinates named by each row. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Glue.Active
open Subgroup Factors Diagonal Consistency
universe u v w t s r
variable {I : Type u} {K : I → Type v} [∀ i, Group (K i)]
    {J : Type w} {strip : J → Finset I}

variable {G : Type t} [Group G] {H : Type s} [Group H]
    {π : H →* G} {D : Extension K π} {B : Extension.Tests π J} {A : System K strip}

structure Model (D : Extension K π) (B : Extension.Tests π J) (A : System K strip) : Prop where
  perRow : ∀ g j, ∃ x, B.ok (g*D.shift x) j
  kernel : ∀ x j, B.right (D.shift x) j ↔ read K (strip j) x ∈ A.rows j

namespace Model
variable (m : Model D B A)

include m in
theorem true_kernel : D.TrueKernel B.source A :=
  fun x => forall_congr' (fun j => m.kernel x j)

def origin (g : H) (j : J) := (m.perRow g j).choose

def offset (g : H) : System.Offsets K strip :=
  fun j => read K (strip j) (m.origin g j)

theorem fixed (g : H) (x : ∀ i, K i) (j : J) :
    B.ok (g*D.shift x) j ↔ read K (strip j) x ∈ coset (m.offset g j) (A.rows j) := by
  let y := m.origin g j
  have a : B.ok (g*D.shift y) j := (m.perRow g j).choose_spec
  have e := B.ratio_shift D (y⁻¹*x) a
  rw [m.kernel,mul_assoc,← map_mul,mul_inv_cancel_left,map_mul,map_inv] at e
  exact e

theorem all (g : H) (x : ∀ i, K i) :
    (∀ j, B.ok (g*D.shift x) j) ↔ A.accepts (m.offset g) x :=
  forall_congr' (m.fixed g x)

theorem choices (g : H) : (∃ h, π h = π g ∧ ∀ j, B.ok h j) ↔ ∃ x, A.accepts (m.offset g) x := by
  constructor
  · rintro ⟨h,e,all⟩
    obtain ⟨x,rfl⟩ := (D.adjust _ _).mp e.symm
    exact ⟨x,(m.all g x).mp all⟩
  rintro ⟨x,hx⟩
  exact ⟨_,by rw [map_mul,D.projected,mul_one],(m.all _ _).mpr hx⟩

end Model
end QIso.Glue.Active
