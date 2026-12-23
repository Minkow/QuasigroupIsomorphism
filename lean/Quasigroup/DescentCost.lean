import Quasigroup.CoordinateFlag
import Quasigroup.ReplySize

/-! Bounds on generating lists after quotient descent. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Gluing.Patch
open Glue
universe u v w r
variable {G : Type u} [Group G] {M : Type v} [AddCommGroup M] [DistribMulAction G M]
  {B : Type w} [Group B] (P : Patch G M) {π : G →* B}

open Schreier Short

theorem size_compressed [Finite G] {s : State G} (h : compressed s) :
    (reply s).number ≤ Nat.log2 (Nat.card G) := by
  rcases s with _ | ⟨r,S⟩
  · exact Nat.zero_le _
  change {x | x ∈ S}.ncard ≤ _
  rw [show {x | x ∈ S} = (S.toFinset : Set G) from Set.ext (fun x => List.mem_toFinset.symm),
    Set.ncard_coe_finset]
  exact S.toFinset_card_le.trans ((Nat.le_log2 Nat.card_pos.ne').mpr h)

theorem zero_size (a : P.Solution 0) : (P.zeroGenerators a).val.ncard = a.val.number := by
  rcases a with ⟨_|⟨x,S⟩,ha⟩
  · exact ((ha 1).mp P.identity).elim
  rfl

theorem program_size [Finite G] {n b : ℕ} {w : M} (d : P.Program w n b)
    (member : G → List G → Bool) (ok : ∀ g s, member g s = true ↔ g ∈ groupOf s)
    (S : List G) (gen : groupOf S = ⊤) :
    (d.compute member ok S gen).val.number ≤ Nat.log2 (Nat.card G) :=
  size_compressed (run_compressed ok
    (show compressed (start (select member S)) from trim ok _) d.queries)


namespace Quiet
variable (q : Quiet π M)

theorem lift_size [Finite B] [Finite G] {S : Set B} (f : ↥S → G)
    (Y : Set π.ker) :
    (Set.range f ∪ π.ker.subtype '' Y).ncard ≤ S.ncard + Y.ncard := by
  apply (Set.ncard_union_le _ _).trans
  refine Nat.add_le_add ?_ (Set.ncard_image_le (Set.toFinite _))
  rw [← Set.image_univ]
  exact (Set.ncard_image_le (Set.toFinite _)).trans (by rw [Set.ncard_univ,Nat.card_coe_set_eq])

theorem solve_size [Finite G] {w : M} (f : q.Section P) (Y : (P.on π.ker).Generators)
    (a : (q.reduce P).Output w) :
    (q.solve P f Y a).val.number ≤ a.val.number + Y.val.ncard := by
  letI : Finite B := Finite.of_surjective π q.onto
  rcases a with ⟨_|⟨b,S⟩,ha⟩
  · exact Nat.zero_le _
  exact lift_size (π := π) (S := S) (q.adjust P
    ((q.reduce P).read (a := ⟨.yes b S,ha⟩) rfl) f) Y.val

end Quiet
end QIso.Gluing.Patch
