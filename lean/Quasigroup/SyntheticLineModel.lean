import Quasigroup.SyntheticMixedLine
import Quasigroup.SyntheticGreedy

/-! Incidence is equivalent to span membership for every triple, including repeated points and lines contained in the horizon. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Geometry.Synthetic
open Finset Rank

variable {P : Space} {a b c d e f g u v w x y z : P.X} {S T : Finset P.X}
variable {h : Horizon P} {i j k l o r s t i' j' k' l' o' r' s' t' : Pt h}
  {p q : Dir h}
variable {F G J : Equiv.Perm (Pt h)}

namespace Vec
variable {U V W : Vec h}
open Submodule
set_option synthInstance.maxHeartbeats 120000
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 760000

theorem ideal_line (o : Pt h) (n : p ≠ q) (c : P.X) : Test o p.val q.val c := by
  unfold Test
  rw [hom_ideal,hom_ideal]
  rcases cases_point h c with ⟨i,rfl⟩|⟨s,rfl⟩
  · rw [hom_affine]
    have f : ¬On p.val q.val i.val :=
      fun t => i.property (h.proper.2.1 p.property q.property t)
    exact iff_of_false f fun t => one_ne_zero ((Coordinates.both _).mp t).1
  rw [hom_ideal,ideal_sum o n]
  exact (show _ ↔ (0 : K h) = 0 ∧ _ from (and_iff_right rfl).symm).trans
    (Coordinates.both _).symm

theorem distinct (o : Pt h) (A : K h) (u : A • hom o a = hom o b) : a = b := by
  have m : A ≠ 0 := by
    rintro rfl
    rw [zero_smul] at u
    exact hom_ne o b u.symm
  rcases cases_point h a with ⟨i,rfl⟩|⟨p,rfl⟩ <;>
    rcases cases_point h b with ⟨j,rfl⟩|⟨q,rfl⟩ <;>
    simp only [hom_affine,hom_ideal] at u
  · have k : A * 1 = 1 := congrArg Prod.fst u
    rw [mul_one] at k
    have s : A • position o i = position o j := congrArg Prod.snd u
    rw [k,one_smul] at s
    exact congrArg Subtype.val ((position o).injective s)
  · have k : A * 1 = 0 := congrArg Prod.fst u
    rw [mul_one] at k
    exact (m k).elim
  · have k : A * 0 = 1 := congrArg Prod.fst u
    rw [mul_zero] at k
    exact (zero_ne_one k).elim
  exact congrArg Subtype.val (proportional.mp ⟨A,congrArg Prod.snd u⟩)

theorem every_line (o : Pt h) (a b c : P.X) : Test o a b c := by
  by_cases n : a = b
  · subst b
    unfold Test
    rw [on_self,Set.pair_eq_singleton,mem_span_singleton]
    exact ⟨fun t => ⟨1,by rw [one_smul,t]⟩,fun ⟨A,u⟩ => distinct o A u⟩
  rcases cases_point h a with ⟨i,rfl⟩|⟨p,rfl⟩ <;>
    rcases cases_point h b with ⟨j,rfl⟩|⟨q,rfl⟩
  · exact affine_line o (fun t => n (congrArg Subtype.val t)) c
  · exact mixed_line o i q c
  · exact (mixed_line o j p c).swap
  exact ideal_line o (fun t => n (congrArg Subtype.val t)) c

def coordinateModel (o : Pt h) : LineModel P.R univ where
  K := K h
  V := Ambient h
  f := hom o
  nz _ _ := hom_ne o _
  covers X _ := by
    obtain ⟨x,A,e⟩ := hom_surj o X
    exact ⟨x,mem_univ _,A,e⟩
  line a _ b _ c _ := every_line o a b c

theorem exists_model (P : Space) : Nonempty (LineModel P.R univ) := by
  obtain ⟨i,_⟩ := avoid (P := P) (S := ∅) (by simp)
  let h := chosen i
  obtain ⟨x,t⟩ := h.proper.2.2
  exact ⟨coordinateModel (h := h) ⟨x,t⟩⟩

end Vec

end QIso.Geometry.Synthetic

