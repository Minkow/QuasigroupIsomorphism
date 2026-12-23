import Quasigroup.PhaseScanExtension

/-! A consistency test after every generator. One first-overlap computation is shared by the surviving assignments. -/
set_option autoImplicit false
namespace QIso.PhaseScan
open Subgroup Short Shifts
universe u v w
variable {n m : ℕ} [NeZero n]
set_option maxHeartbeats 650000
variable {G : Type u} [Group G] {X : Type v} [MulAction G X]
    {S : List G} {L : List (ZMod n)} {x : X}

variable [DecidableEq X] [Fintype X]

def trials (g : G) (x : X) (S : List G) (F : Finset (List (ZMod n))) :=
  let p := overlap g S x
  F.biUnion (extend g x S p)

def scan (n : ℕ) (x : X) : List G → Finset (List (ZMod n))
  | [] => {[]}
  | g::T => (trials g x T (scan n x T)).filter fun P => test x (g::T) P = true

theorem correct : L ∈ scan n x S ↔ Fits x S L := by
  induction S generalizing L with
  | nil =>
    constructor
    · simp only [scan,Finset.mem_singleton]
      rintro rfl
      exact Fits.base x
    · intro h
      have e := h.1.symm
      simpa [scan] using List.eq_nil_of_length_eq_zero e
  | cons g S ih =>
    rw [scan,Finset.mem_filter]
    constructor
    · rintro ⟨t,ok⟩
      obtain ⟨M,m,b⟩ := Finset.mem_biUnion.mp t
      obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp b
      exact (fits_iff (S := g::S) (L := a::M) (congrArg Nat.succ (ih.mp m).1)).mpr ok
    · intro h
      refine ⟨?_,(fits_iff h.1).mp h⟩
      cases L with
      | nil => have e := h.1; simp at e
      | cons a M =>
        exact Finset.mem_biUnion.mpr ⟨M,ih.mpr h.tail,extension h (minimum g S x)⟩

def accept (x : X) (S : List G) (L : List (ZMod n)) : Bool :=
  S.length == L.length && test x S L

omit [NeZero n] in
theorem accept_iff : accept x S L = true ↔ Fits x S L := by
  rw [accept,Bool.and_eq_true,beq_iff_eq]
  exact ⟨fun h => (fits_iff h.1).mpr h.2,fun h => ⟨h.1,(fits_iff h.1).mp h⟩⟩

end QIso.PhaseScan

