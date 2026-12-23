import Quasigroup.NameCacheSparse

/-! The old class has its own tag. The other entries are the entire set of witnesses for the three operation slots, with no multiplicities. -/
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

def data (A : Profile P V) (j : ℕ) (x : α) : Set (More (Index A j))
  | .inl i => label A j x = i
  | .inr z => z ∈ observe P (↑A.H.S) (relation A j) x

omit [Fintype α] in
theorem split (A : Profile P V) (j : ℕ) (x y : α) :
    relation A (j+1) x y ↔ data A j x = data A j y := by
  unfold relation
  rw [Glue.step,refine,Setoid.inf_iff_and,Setoid.ker_def]
  constructor
  · rintro ⟨u,h⟩
    have e : label A j x = label A j y := Quotient.sound u
    apply Set.ext
    rintro (i|z)
    · exact iff_of_eq (congrArg (· = i) e)
    exact Set.ext_iff.mp h z
  intro h
  have v : label A j x = label A j y := (Set.ext_iff.mp h (.inl (label A j y))).mpr rfl
  exact ⟨Quotient.exact v,Set.ext fun a => Set.ext_iff.mp h (.inr a)⟩

theorem same (A : Profile P V) (j : ℕ) (x : α) :
    NameCache.sparse A j x = writeRow (data A j x) :=
  NameCache.dense_eq A j x _ (fun _ => Iff.rfl) (fun _ => Iff.rfl)

def later (A : Profile P V) (j : ℕ) : Rows (Index A (j+1)) (More (Index A j)) where
  row := Quotient.lift (NameCache.sparse A j) (by
    intro x y r
    rw [same,same,(split A j x y).mp r])
  inj := by
    intro i k
    obtain ⟨x,rfl⟩ := Quotient.mk_surjective i
    obtain ⟨y,rfl⟩ := Quotient.mk_surjective k
    intro h
    change NameCache.sparse A j x = NameCache.sparse A j y at h
    rw [same,same] at h
    exact (encode A _ (data A j) (split A j)).inj
      (a₁ := label A (j+1) x) (a₂ := label A (j+1) y) h

theorem entries (A : Profile P V) (j : ℕ) (i : Index A (j+1)) :
    ((later A j).row i).card ≤ 3 * Fintype.card α + 1 := by
  obtain ⟨x,rfl⟩ := Quotient.mk_surjective i
  exact NameCache.sparse_count A j x

theorem was (A : Profile P V) (j : ℕ) (x : α) (i : Index A j) :
    Sum.inl i ∈ (later A j).row (label A (j+1) x) ↔ label A j x = i :=
  NameCache.tag A j x i

theorem witness (A : Profile P V) (j : ℕ) (x : α) (a : Code (relation A j)) :
    Sum.inr a ∈ (later A j).row (label A (j+1) x) ↔
      a ∈ observe P ↑A.H.S (relation A j) x :=
  NameCache.record A j x a

end QIso.NameRounds

