import Quasigroup.FibreArcProbe
import Quasigroup.ReturnSimple

/-! One successful trial at a simple position recovers the mask of every legal homogeneous element with that value. Hence the successful probes realize exactly the previously specified changes. -/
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
variable (F : SimpleBuild K) [Fintype I] [Nonempty J] (h : A.Full)
variable [∀ i, Fintype (F.Factor i)] {T : Test F.Factor} (t : Sound T (F.initial h 1))

include t
theorem recover_mask (x : A.kernel) (i : F.Index) :
    probe T ⟨i,F.values x i⟩ = F.values (F.mask h {(F.network h 1).part i} x) := by
  let N := F.network h 1
  apply recovers t N
  · exact (F.kernel h (F.mask h {(F.network h 1).part i} x)).property
  · rw [F.masked,if_pos (mem_singleton_self _)]
  · intro j ne
    rw [F.masked,if_neg (fun he => ne (mem_singleton.mp he).symm)]

theorem legal_probe (x : A.kernel) (i : F.Index) :
    use T ⟨i,F.values x i⟩ = true := by
  rw [usable t,recover_mask F h t x i]
  refine ⟨?_,(F.kernel h (F.mask h {(F.network h 1).part i} x)).property⟩
  rw [F.masked,if_pos (mem_singleton_self _)]

theorem hit_single (z : Σ i, F.Factor i) (ok : use T z = true) :
    ∃ m : F.Menu h, probe T z = F.values (F.single h m) := by
  obtain ⟨e,v⟩ := (usable t _).mp ok
  let x := (F.kernel h).symm ⟨probe T z,v⟩
  let N := F.network h 1
  have eq : F.values x = probe T z :=
    congrArg Subtype.val ((F.kernel h).apply_symm_apply ⟨_,v⟩)
  refine ⟨⟨N.part z.1,N.read (F.kernel h x) _⟩,?_⟩
  rw [F.single_read,← recover_mask F h t,eq,e]

theorem all_single (m : F.Menu h) :
    ∃ z, use T z = true ∧ probe T z = F.values (F.single h m) := by
  let x := (F.kernel h).symm m.snd.property.choose
  refine ⟨⟨m.1.out,F.values x m.1.out⟩,legal_probe F h t x m.1.out,?_⟩
  rw [recover_mask F h t x m.1.out,(F.network h 1).out]
  rfl

end QIso.FibreArc

