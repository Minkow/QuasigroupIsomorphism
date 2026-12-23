import Quasigroup.NameRoundsClasses

/-! The extra tag at round zero distinguishes the permanent root from an outside point with the same vector tokens. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.NameRounds
open Equiv Short Schreier Glue Geometry Outline NameLift
universe u v w t
variable {α β V W : Type u} [Fintype α] [Fintype β] {P : Table α} {Q : Table β}
  {A : Profile P V} {B : Profile Q W} {j n c : ℕ} {ε : ℝ}
set_option maxHeartbeats 2500000
set_option synthInstance.maxSize 16000
set_option synthInstance.maxHeartbeats 260000

def raw (A : Profile P V) (x : α) : Set (Start V)
  | .inl _ => x ∈ A.H.S
  | .inr a => a ∈ A.pos x

omit [Fintype α] in
theorem initial (A : Profile P V) (x y : α) :
    relation A 0 x y ↔ raw A x = raw A y := by
  change A.E x y ↔ _
  rw [A.colors]
  constructor
  · rintro ⟨r,h⟩
    ext a
    cases a with
    | inl => exact r
    | inr a => exact Set.ext_iff.mp h a
  intro h
  exact ⟨Set.ext_iff.mp h (.inl PUnit.unit),
    Set.ext fun a => Set.ext_iff.mp h (.inr a)⟩

variable [Fintype V]
def first (A : Profile P V) : Rows (Index A 0) (Start V) :=
  encode A 0 (raw A) (initial A)

omit [Fintype α] in
theorem start_root (A : Profile P V) (x : α) (u : PUnit.{u+1}) :
    Sum.inl u ∈ (first A).row (label A 0 x) ↔ x ∈ A.H.S := entry (raw A x) (.inl u)

omit [Fintype α] in
theorem start_pos (A : Profile P V) (x : α) (a : V) :
    Sum.inr a ∈ (first A).row (label A 0 x) ↔ a ∈ A.pos x := entry (raw A x) (.inr a)

variable [Fintype W] [Add V] [Add W] {d : A.Names ≃ B.Names} {g : V ≃+ W}

theorem start_move (m : Match A B d g) {x : α} {y : β}
    (h : d (A.name x) = B.name y) :
    Move (sumCongr (Equiv.refl PUnit) g.toEquiv)
      ((first A).row (label A 0 x)) ((first B).row (label B 0 y)) := by
  rintro (u|v)
  · exact (start_root A x u).trans ((m.membership h).trans (start_root B y u).symm)
  exact (start_pos A x v).trans ((m.positions h v).trans (start_pos B y (g v)).symm)

end QIso.NameRounds

