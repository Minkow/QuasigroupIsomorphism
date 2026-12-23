import Supplement.Cayley.Transport
import Supplement.Trace.Conclusion

/-!
# Application to finite groups given by Cayley tables

The group structures need not be on the same type. Each numbering is
an arbitrary equivalence with the label set. The number of table-search
operations and the length of the structural record transfer directly.
We make no cost assertion for obtaining numberings or translating data.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement
open Equiv Short Schreier Glue KnownBoard Latin
universe u v w t
set_option synthInstance.maxSize 21000
set_option synthInstance.maxHeartbeats 360000
set_option maxHeartbeats 4400000

namespace Cayley
variable {G : Type u} {H : Type v} [Group G] [Group H] {n c k : ℕ} {ε : ℝ}
  (law : Laws.{0} c) (z : FibreScale.Ready n c ε) (e : G ≃ Fin n) (d : H ≃ Fin n)

structure Result (e : G ≃ Fin n) (d : H ≃ Fin n) (s : State (Perm (Fin n)))
    (P : (G ≃* H) → Prop) (A : Subgroup (MulAut G)) (r : Trace.Reader)
    (p : Trace.Bits) (spent : ℕ) (bound : ℝ) : Prop where
  safe : Safe e d s
  output : Specification e d s safe P A (Mode.childLimit n)
  member : ∀ a : G ≃* H, Sims.Cache.accepts (Equiv.refl _) s (encode e d a) = true ↔ P a
  record : Trace.Certificate r p (¬ ∃ a, P a) bound
  count : (spent : ℝ) ≤ bound

def Plain : Prop :=
  Result e d (Rebuilt.answer law z (table e) (table d)) (fun _ => True) ⊤
    (Trace.plain law z (table e) (table d)) (Trace.recordOf law z (table e) (table d))
    (Rebuilt.total law z (table e) (table d)) (Rebuilt.limit n c ε)

theorem plain : Plain law z e d := by
  let P := table e
  let Q := table d
  have ok : Safe e d (Rebuilt.answer law z P Q) :=
    fun _ _ t => ⟨(Rebuilt.short_output law z P Q t).1,(Rebuilt.short_output law z P Q t).2.1.le⟩
  refine ⟨ok,uncolored e d _ ok _ (fun _ _ t => (Rebuilt.short_output law z P Q t).2.1) (Rebuilt.rejects law z P Q)
    (fun _ _ t => (Rebuilt.short_output law z P Q t).2.2),?_,?_,Rebuilt.total_bound law z P Q⟩
  · intro a
    rw [Sims.Cache.accepts_iff]
    exact iff_of_true ((Schreier.finish (Rebuilt.answer_exact law z P Q) _).mp
      (encode_iso e d a)) trivial
  apply (Trace.plain_certificate law z P Q).congr
  exact not_congr ((exists_iff e d).trans exists_true_iff_nonempty.symm)

variable (room : 3*(k+1) ≤ NameBoard.width n ε)
  {I : Type w} (r : I → ℕ) {C : I → Type t} (f : Data G r C) (h : Data H r C)

def Colored : Prop :=
  let x := relabel e r f
  let y := relabel d r h
  let s := Colors.ordinary law z (table e) (table d) room r x y
  Result e d s.1 (Agree r f h) (fixing r f)
    (Trace.ordinaryReader law z room r x y (table e) (table d))
    (Trace.recordOf law z (table e) (table d)) s.2 (Rebuilt.limit n c ε)

theorem colored (b : ∀ i, r i ≤ k) : Colored law z e d room r f h := by
  let P := table e
  let Q := table d
  let x := relabel e r f
  let y := relabel d r h
  obtain ⟨out,count⟩ := Colors.ordinary_correct law z P Q room r b x y
  refine ⟨color_safe e d r f h out,transported e d r f h out,?_,?_,count⟩
  · intro a
    apply (out.2.2 (encode e d a)).trans
    exact ⟨fun u => (agree_iff e d r f h a).mp u.2,
      fun u => ⟨encode_iso e d a,(agree_iff e d r f h a).mpr u⟩⟩
  exact (Trace.ordinary_all law z room r b x y P Q).congr
    (out.1.trans (not_congr (exists_colored_iff e d r f h)))

end Cayley

theorem Inputs.groups (h : Inputs.{0}) (k : ℕ) :
    ∀ᶠ n : ℕ in Filter.atTop, ∃ (z : FibreScale.Ready n 40 Rebuilt.saving)
        (room : 3*(k+1) ≤ NameBoard.width n Rebuilt.saving),
      ∀ (G : Type u) (H : Type v) [Group G] [Group H] (e : G ≃ Fin n) (d : H ≃ Fin n),
        Cayley.Plain h.laws z e d ∧
        ∀ {I : Type w} (r : I → ℕ) {C : I → Type t}, (∀ i, r i ≤ k) →
          ∀ (f : Cayley.Data G r C) (g : Cayley.Data H r C),
            Cayley.Colored h.laws z e d room r f g := by
  filter_upwards [h.concrete,Colors.eventually_width k
    (show 0 < Rebuilt.saving by norm_num [Rebuilt.saving])] with n t room
  obtain ⟨z,_⟩ := t
  refine ⟨z,room,?_⟩
  intro G H _ _ e d
  refine ⟨Cayley.plain h.laws z e d,?_⟩
  intro I r C b f g
  exact Cayley.colored h.laws z e d room r f g b

end QIso.Supplement
