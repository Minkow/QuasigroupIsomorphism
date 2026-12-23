import Quasigroup.DerivedRun
import Quasigroup.MixedInput
import Quasigroup.InnerWeights

/-! Computation takes place on a group with a membership routine.
Only the image acting on the module needs to be soluble. -/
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

structure Source (J : Type r) (G : Type u) [Group J] [Group G] (b : ℕ)
    extends Mixed.Input J where
  proj : J →* G
  onto : Function.Surjective proj
  equal : G → G → Bool
  eq_iff : ∀ x y, equal x y = true ↔ x = y
  room : Nat.card J < 2^(b+1)

namespace Source
variable (s : Source J G b)

def image (T : List J) := (groupOf T).map s.proj

theorem generates : s.image s.gens = ⊤ := by
  rw [image,s.all,Subgroup.map_top_of_surjective _ s.onto]

theorem normal [(groupOf T).Normal] : (s.image T).Normal :=
  Subgroup.Normal.map inferInstance s.proj s.onto

theorem of_member {t : J} (m : t ∈ T) : s.proj t ∈ s.image T :=
  Subgroup.mem_map_of_mem _ (Subgroup.subset_closure m)

theorem join (T V : List J) : s.image (T++V) = s.image T ⊔ s.image V := by
  have e : {x | x ∈ T++V} = {x | x ∈ T} ∪ {x | x ∈ V} := by ext; simp
  unfold image groupOf
  rw [e,Subgroup.closure_union,Subgroup.map_sup]

theorem under (T : List J) (U : Subgroup G) :
    s.image T ≤ U ↔ ∀ t ∈ T, s.proj t ∈ U := by
  rw [image,Subgroup.map_le_iff_le_comap]
  exact Subgroup.closure_le _

theorem derived (T : List J) [(groupOf T).Normal] [Finite J] :
    let Y := NormalList.derive s.member s.gens b T
    groupOf Y = ⁅groupOf T,groupOf T⁆ ∧
    s.image Y = ⁅s.image T,s.image T⁆ ∧ Y.length ≤ b := by
  intro Y
  obtain ⟨e,k⟩ := NormalList.step s.test s.all s.room T
  refine ⟨e,?_,Nat.le_of_lt_succ ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
    (k.trans_lt s.room))⟩
  rw [image,e,map_commutator]
  rfl

include s in
theorem bits [Finite J] : Nat.card G < 2^(b+1) :=
  (Nat.card_le_card_of_surjective _ s.onto).trans_lt s.room

end Source

end QIso.Soluble.Search
