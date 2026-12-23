import Quasigroup.OrbitRename

/-! Move product closure, both divisions, and the distinguished
orbit through a table correspondence. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Geometry.Correspondence
open Finset Probe Rank FSize
universe u v w
variable {α : Type u} {β : Type v} {Ω Γ : Type w}
    [Fintype α] [Fintype β] [DecidableEq Ω] [DecidableEq Γ] [Fintype Ω] [Fintype Γ]
    {P : Table α} {Q : Table β} {C M s k h : ℕ}
    {A : Finset Ω} {B : Finset Γ} {G : OrbitData P Ω C M} {J : OrbitData Q Γ C M}
    (f : Correspondence G J A B)

variable (U : Completion G A s k h) {E : Stable B s} (r : f.w.Related U.D.F E.F)

include r in
theorem in_row (S : Finset Γ) (x : α) :
    J.index (f.e x) ∈ E.F S ↔ U.H.index x ∈ U.D.F (S.image f.w.e.symm) := by
  rw [← f.name, U.same_index]
  simpa [Marked.symm] using r.back.at_entry S (f.w.e (G.index x))

def targetRows (r : f.w.Related U.D.F E.F) : OrbitRows Q E C M where
  index := J.index
  root := J.root
  positive := J.positive
  low := J.low
  high := J.high
  unit S hn := by
    rw [← f.zero]
    simpa [Marked.symm,U.same_root] using
      (r.back.at_entry S (f.w.e G.root)).mpr (by
        simpa [Marked.symm,U.same_root] using U.H.unit (S.image f.w.e.symm) (card_image_le.trans hn))
  prod S hn a b := by
    obtain ⟨x,rfl⟩ := f.e.surjective a
    obtain ⟨y,rfl⟩ := f.e.surjective b
    rw [← f.iso,f.in_row U r,f.in_row U r,f.in_row U r]
    exact U.H.prod _ (card_image_le.trans hn) x y
  left S hn a b := by
    obtain ⟨x,rfl⟩ := f.e.surjective a
    obtain ⟨y,rfl⟩ := f.e.surjective b
    rw [← f.iso,f.in_row U r,f.in_row U r,f.in_row U r]
    exact U.H.left _ (card_image_le.trans hn) x y
  right S hn a b := by
    obtain ⟨x,rfl⟩ := f.e.surjective a
    obtain ⟨y,rfl⟩ := f.e.surjective b
    rw [← f.iso,f.in_row U r,f.in_row U r,f.in_row U r]
    exact U.H.right _ (card_image_le.trans hn) x y

end QIso.Geometry.Correspondence
