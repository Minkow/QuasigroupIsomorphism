import Quasigroup.SplitRows

/-! A preimage at one short row can be changed off the row without
affecting the row condition. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Glue.Active
open Subgroup
universe u v w t s r
variable {I : Type u} {K : I → Type v} [∀ i, Group (K i)]
    {J : Type w} {strip : J → Finset I}

namespace System
variable (A : System K strip)

variable {M : I → Type t} [∀ i, Group (M i)]

theorem row_image (f : ∀ i, K i →* M i) (j : J) (x : ∀ i, K i) :
    read M (strip j) (product f x) ∈ (A.coarse f).rows j ↔
      ∃ y, read K (strip j) y ∈ A.rows j ∧ product f y = product f x := by
  change onRow f (strip j) (read K (strip j) x) ∈ (A.rows j).map (onRow f (strip j)) ↔ _
  rw [Subgroup.mem_map]
  constructor
  · rintro ⟨t,h,e⟩
    let y := fun i => if hi : i ∈ strip j then t ⟨i,hi⟩ else x i
    have eq : read K (strip j) y = t := funext fun i => dif_pos i.property
    refine ⟨y,by rwa [eq],?_⟩
    funext i
    change f i (y i) = f i (x i)
    by_cases hi : i ∈ strip j
    · rw [show y i = _ from dif_pos hi]
      exact congrFun e ⟨i,hi⟩
    rw [show y i = _ from dif_neg hi]
  rintro ⟨y,h,e⟩
  exact ⟨_,h,congrArg (read M (strip j)) e⟩

end System
end QIso.Glue.Active
