import Quasigroup.FibreArcPair

/-! A Boolean pair entry scans the row together with its two incident batches. Repeated names cost nothing extra. The arity bound is five when original rows have arity three. -/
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

variable [∀ i, Finite (K i)] [Finite J] (W : Row K strip)
abbrev Box (S : Finset I) (i k : F.Index) := Tuple K (span F S i k)

def inspectRow (i k : F.Index) (a : F.Factor i) (d : F.Factor k)
    (j : J) (y : Box F (strip j) i k) :=
  let x := extend (span F (strip j) i k) y
  W j (Glue.Active.read K (strip j) x) && decide (F.pack x i = a) &&
    decide (F.pack x k = d)

def scan : Test F.Factor := fun i k a d =>
  (BatchSlice.list J).all fun j =>
    (BatchSlice.list (Box F (strip j) i k)).any (inspectRow F W i k a d j)

theorem accurate {b : Offsets K strip} (h : A.Full) (t : Accurate W A b) :
    Sound (scan F W) (F.initial h b) := by
  intro i k a d
  rw [projections,scan,List.all_eq_true]
  simp only [List.any_eq_true,inspectRow,Bool.and_eq_true,decide_eq_true_eq,t _ _]
  constructor
  · intro w j
    obtain ⟨y,_,⟨hy,hi⟩,hk⟩ := w j (BatchSlice.present _)
    exact ⟨_,hy,hi,hk⟩
  · intro w j _
    obtain ⟨x,hx,hi,hk⟩ := w j
    obtain ⟨e,f,g⟩ := restrict F (strip j) i k x
    exact ⟨_,BatchSlice.present _,⟨e.symm ▸ hx,f.trans hi⟩,g.trans hk⟩

omit [Finite J] in
theorem bound {s M : ℕ} (pos : 0 < M) (cap : ∀ i, Nat.card (K i) ≤ M)
    (i k : F.Index) (S : Finset I) (hs : S.card ≤ s) :
    (BatchSlice.list (Box F S i k)).length ≤ M^(s+2) := by
  rw [BatchSlice.size,Box,Tuple,Nat.card_pi]
  have h := prod_le_prod' (s := univ) (fun x _ => cap (x : ↥(span F S i k)).val)
  rw [prod_const,card_univ,Fintype.card_coe] at h
  refine h.trans (Nat.pow_le_pow_right pos ?_)
  have h₁ := card_insert_le k.1 S
  have h₂ := card_insert_le i.1 (insert k.1 S)
  unfold span
  omega

end QIso.FibreArc

