import Quasigroup.PaddedRows
import Quasigroup.Components

/-! Exact encoding of the entire fixed-base problem by the initial
pair relations. No independent bijection or compatibility assumption
on two different rows is supplied by the caller. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Glue.Active
open Subgroup Factors Diagonal Consistency
universe u v w t s r
variable {I : Type u} {K : I → Type v} [∀ i, Group (K i)]
    {J : Type w} {strip : J → Finset I}

namespace SimpleBuild
variable (D : SimpleBuild K) {A : System K strip} (full : A.Full)
    (b : System.Offsets K strip)

def rows : Diagonal.Rows D.Factor (fun j => ↥(A.pad j)) where
  π j x := (D.unpack x).comp (project (A.pad j) x.fst)
  onto j x := (D.unpack_onto x).comp (A.pad_full full j x.fst)
  nonab x := D.nonab x.fst x.snd
  shift j := D.pack (System.extend (strip j) (b j))

theorem legal (x : ∀ i, K i) : (D.rows full b).rowOK (D.pack x) ↔ A.accepts b x := by
  apply forall_congr'
  intro j
  rw [A.pad_translated]
  refine exists_congr fun t => ?_
  have point (i : D.Index) :
      (D.rows full b).shift j i * (D.rows full b).π j i t =
        D.pack (System.extend (strip j) (b j)*t.val) i := by rw [map_mul]; rfl
  simp only [point,← funext_iff,D.pack.injective.eq_iff]

variable [Fintype I]

abbrev initial := (D.rows full b).initial

theorem exact (x : ∀ i, K i) : Satisfies (D.initial full b) (D.pack x) ↔ A.accepts b x :=
  ((D.rows full b).row_iff _).symm.trans (D.legal full b x)

def identify : {x // A.accepts b x} ≃ Solution (D.initial full b) :=
  D.pack.toEquiv.subtypeEquiv (fun x => (D.exact full b x).symm)

def kernel : A.kernel ≃ Solution (D.initial full 1) :=
  D.pack.toEquiv.subtypeEquiv (fun x =>
    (A.member x).trans ((A.one_iff x).symm.trans (D.exact full 1 x).symm))

variable [Nonempty J]

abbrev network := (D.rows full b).network

theorem solved : ∃ m, stage (D.initial full b) (m+1) = stage (D.initial full b) m ∧
    ((∃ x, A.accepts b x) ↔ ∀ i, ∃ a, stage (D.initial full b) m i i a a) := by
  obtain ⟨m,eq,h⟩ := (D.rows full b).simultaneous
  refine ⟨m,eq,Iff.trans ?_ h⟩
  constructor
  · rintro ⟨x,hx⟩
    exact ⟨_,(D.legal full b x).mpr hx⟩
  rintro ⟨y,hy⟩
  obtain ⟨x,rfl⟩ := D.pack.surjective y
  exact ⟨x,(D.legal full b x).mp hy⟩

end SimpleBuild
end QIso.Glue.Active
