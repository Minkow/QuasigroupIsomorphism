import Quasigroup.FibreArcRows
import Quasigroup.SimpleNetwork

/-! Exact pair projections of a translated padded row. A single tuple supplies both values, including when the two positions belong to one batch or coincide. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FibreArc
open Consistency Glue Glue.Active Finset
universe u v w t r
variable {I : Type u} {K : I → Type v} [∀ i, Group (K i)]
    {J : Type w} {strip : J → Finset I} {A : System K strip}
    {G : Type t} [Group G] {H : Type r} [Group H]
    {π : H →* G} {D : Extension K π} {B : Extension.Tests π J}
set_option maxHeartbeats 2500000
set_option synthInstance.maxSize 18000
variable (F : SimpleBuild K) 
open Glue.Active.System

variable (h : A.Full) (b : Offsets K strip)

theorem projections (i k : F.Index) (a : F.Factor i) (d : F.Factor k) :
    F.initial h b i k a d ↔ ∀ j, ∃ x : ∀ l, K l,
      Glue.Active.read K (strip j) x ∈ coset (b j) (A.rows j) ∧
      F.pack x i = a ∧ F.pack x k = d := by
  have key (j : J) (x : A.pad j) (l : F.Index) :
      (F.rows h b).shift j l * (F.rows h b).π j l x =
        F.pack (extend (strip j) (b j) * x.val) l := by
    rw [map_mul]
    rfl
  constructor
  · intro w j
    obtain ⟨x,hi,hk⟩ := w j
    rw [key] at hi hk
    exact ⟨_,(A.pad_translated b _ j).mpr ⟨x,rfl⟩,hi,hk⟩
  · intro w j
    obtain ⟨x,hx,hi,hk⟩ := w j
    obtain ⟨u,rfl⟩ := (A.pad_translated b x j).mp hx
    exact ⟨u,(key _ _ _).trans hi,(key _ _ _).trans hk⟩

def span (S : Finset I) (i k : F.Index) := insert i.1 (insert k.1 S)
theorem extract (E : Finset I) (x : ∀ i, K i) (l : I) (hl : l ∈ E) :
    extend E (Glue.Active.read K E x) l = x l := dif_pos hl

theorem restrict (S : Finset I) (i k : F.Index) (x : ∀ l, K l) :
    let T := span F S i k
    let y := extend T (Glue.Active.read K T x)
    Glue.Active.read K S y = Glue.Active.read K S x ∧ F.pack y i = F.pack x i ∧
      F.pack y k = F.pack x k := by
  refine ⟨?_,?_,?_⟩
  · funext z
    exact extract _ x z.val (by simp [span,z.property])
  · exact congrArg (F.unpack i) (extract _ x _ (by simp [span]))
  · exact congrArg (F.unpack k) (extract _ x _ (by simp [span]))

end QIso.FibreArc

