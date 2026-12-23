import Quasigroup.BranchCount

/-! Restrict a cocycle to a subgroup with a bounded orbit of cosets.
The generator input and every branch target are determined by the
original problem. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Gluing.Patch
open Glue Short Schreier
universe u v
variable {G : Type u} [Group G] {M : Type v} [AddCommGroup M] [DistribMulAction G M]
  (P : Patch G M) (w : M) (H : Subgroup G)

structure Restriction (H : Subgroup G) (S : List G) (b : ℕ) where
  generators : List H
  reps : List G
  generates : groupOf generators = ⊤
  cover : Covers H reps
  number : reps.length ≤ b
  size : generators.length ≤ 2*S.length*b

variable {H} {S : List G} {b : ℕ}

def buildRestriction (H : Subgroup G) (test : G → Bool) (S : List G) (b : ℕ)
    (ok : ∀ g, test g = true ↔ g ∈ H) (gen : groupOf S = ⊤) (lim : Small (groupOf S) H b) :
    Restriction H S b := by
  obtain ⟨h,d⟩ := closed ok lim
  let T := tour test S b
  have eq := Schreier.generates ok h d (by rw [gen]; exact le_top)
  refine ⟨subgroupList H _ eq,T,subgroup_gen H eq,covers_tour H ok gen lim,
    lim _ h.inside h.unique,?_⟩
  rw [subgroup_length]
  exact intersection_size ok lim

namespace Restriction
variable (R : Restriction H S b)

def merge (solve : ∀ v, (P.on H).Solution v) : P.Solution w := P.byCover w H solve R.reps R.cover

theorem output [Finite G] (solve : ∀ v, (P.on H).Solution v) {a : ℕ}
    (bound : ∀ v, (solve v).val.number ≤ a) :
    (R.merge P w solve).val.number ≤ a + (b-1) :=
  (P.gather_size w H solve R.reps bound).trans (Nat.add_le_add_left (Nat.sub_le_sub_right R.number 1) a)

end Restriction
end QIso.Gluing.Patch
