import Quasigroup.CutAnswer

/-! Use a single restriction of bounded index for arbitrary later
subgroups. There is no recursive multiplication of the coset counts. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Gluing.Calls
open Short Glue Schreier Tensor
universe u v
variable {G : Type u} [Group G] [Finite G] {H J : Subgroup G} {b : ℕ}
    {M : Type v} [AddCommGroup M] [DistribMulAction G M]

variable {test : G → Bool} (hit : ∀ g, test g = true ↔ g ∈ H)
    {member : G → List G → Bool} (ok : ∀ g S, member g S = true ↔ g ∈ groupOf S)
    (bound : H.index ≤ b) (solve : Solver H M)

def afterCut : Solver G M := by
  intro S P v
  let J := groupOf S
  let q := partition H (internal S) hit ok bound (internal_all S)
  let m := fun (x : J) (L : List J) => member x.val (L.map J.subtype)
  have a : ∀ x L, m x L = true ↔ x ∈ groupOf L := Sims.member_subtype ok _
  let out := Records.join (q.branches P v solve)
  refine ⟨Soluble.shrink m out,fun x => (q.united P v solve x).trans
    (Soluble.shrink_eq a out x).symm,?_⟩
  match eq : Soluble.shrink m out with
  | none => trivial
  | some (x,T) => exact Soluble.short_reply a out eq

include hit bound in
theorem cost (U : List J) :
    let k := fun x : J => test x.val
    let L := tour k U b
    L.length ≤ b ∧ (raw k U L).length ≤ 2*U.length*b := by
  intro k L
  have v : ∀ x, k x = true ↔ x ∈ H.subgroupOf J := fun x => hit x.val
  have lim := relative H U bound
  have f := (closed v lim).1
  have le : L.length ≤ b := lim _ f.inside f.unique
  exact ⟨le,by rw [raw_count]; exact Nat.mul_le_mul_left _ le⟩

theorem limits (S : List G) (P : Patch (groupOf S) M) (v : M) :
    let q := partition H (internal S) hit ok bound (internal_all S)
    (q.branches P v solve).length ≤ b ∧
      2^q.keys.length ≤ Nat.card (groupOf S) ∧
      (reply (afterCut hit ok bound solve S P v).val).Correct (fun g => P.error g = v) := by
  intro q
  exact ⟨q.count P v solve,q.short,(afterCut hit ok bound solve S P v).property.1⟩

end QIso.Gluing.Calls
