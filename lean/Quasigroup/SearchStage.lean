import Quasigroup.SearchMiddle
import Quasigroup.SearchDerived

/-! During one pass the kernel is fixed. Only its quotient needs
chief prices. The list T generates the full preimage of the current centralizer. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Soluble.Search
open Subgroup Linear Cross
universe u v w r
variable {G : Type u} [Group G] {Q : Type v} [Group Q] {π : G →* Q}
    {B L U X Z : Subgroup G} {A R : Subgroup Q}
    {M : Type w} [AddCommGroup M] {ρ : Rep G M} {N a p b : ℕ}

open Short Schreier
variable {J : Type r} [Group J] {S T V : List J}

variable {s : Source J G b}

structure Stage (s : Source J G b) (π : G →* Q) (R : Subgroup Q) (T : List J) : Prop where
  paid : Paid R 9
  inside : R.comap π ≤ cent π.ker
  exact : groupOf T = (cent (R.comap π)).comap s.proj
  short : T.length ≤ b

namespace Stage
variable (d : Stage s π R T)

include d

theorem normal : (groupOf T).Normal := by
  letI := d.paid.normal
  rw [d.exact]
  infer_instance

theorem image : s.image T = cent (R.comap π) := by
  rw [Source.image,d.exact,Subgroup.map_comap_eq_self_of_surjective s.onto]

theorem contains : π.ker ≤ s.image T := by rw [d.image]; exact cent_flip d.inside

theorem central : s.image T ≤ cent π.ker := by
  rw [d.image]
  exact centralizer_le (ker_le_comap π R)

theorem self : π.ker ≤ cent π.ker := d.contains.trans d.central

end Stage

theorem start_stage [Finite J] [Finite G] (rep : s.image V = π.ker)
    (ab : π.ker ≤ cent π.ker) (size : Nat.card π.ker ≤ N) :
    Stage s π ⊥ (s.central N s.gens V) := by
  haveI : (s.image V).Normal := by rw [rep]; infer_instance
  have eq : (⊥ : Subgroup Q).comap π = π.ker := rfl
  refine ⟨Paid.empty _ _,eq.le.trans ab,?_,s.central_short ..⟩
  rw [s.first_center (V := V) (by rw [rep]; exact size),rep,eq]

variable [Finite Q] [Finite M] [Nontrivial M]

theorem Stage.done (d : Stage s π R T) (sur : Function.Surjective π)
    (free : FreeOn ρ π.ker) (test : G → Bool)
    (ok : ∀ g, test g = true ↔ g ∈ π.ker) (halt : s.dark test T = true)
    (size : Cross.Small M p a) :
    Nat.card Q ≤ (a*a)^10 := by
  have cen : cent (R.comap π) ≤ π.ker := by
    rw [←d.image,←Subgroup.map_eq_bot_iff]
    exact (s.dark_iff test ok _).mp halt
  have comm : ∀ t : cent R, ∀ x ∈ R.comap π, π x * t.val = t.val * π x :=
    fun t x h => mem_centralizer_iff.mp t.property _ h
  have bound := residual (commuting d.self)
    (fun x z => mem_centralizer_iff.mp (cent_flip d.inside z.property) _ x.property)
    free π rfl sur (cent R) comm (inf_le_left.trans cen) size
  have le := (Subgroup.card_le_of_le d.paid.comm).trans bound
  rw [pow_succ' _ 9]
  exact d.paid.charged.trans (Nat.mul_le_mul bound (Nat.pow_le_pow_left le _))

end QIso.Soluble.Search
