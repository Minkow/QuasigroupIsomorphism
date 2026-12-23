import Quasigroup.SearchSource
import Quasigroup.PackedPerm

/-! Concrete source presentation by array permutations. Both group
membership and equality use point operations on the chosen base. -/
set_option autoImplicit false
namespace QIso.Soluble.Search
open Short Sims
variable {n b : ℕ}

def agree (x y : Packed n) :=
  (List.finRange n).all fun i => x.read i == y.read i

theorem agree_iff (x y : Packed n) : agree x y = true ↔ x = y := by
  rw [agree,List.all_eq_true]
  refine ⟨fun h => (Packed.equiv n).injective (Equiv.ext fun i =>
    eq_of_beq (h i (List.mem_finRange i))),?_⟩
  intro e
  simp [e]

def packed (S : List (Packed n)) (limit : n.factorial < 2^(b+1)) :
    Source (groupOf S) (groupOf S) b where
  gens := internal S
  all := internal_all S
  member g T := Sims.member (List.finRange n) n g.val (T.map (groupOf S).subtype)
  test := member_subtype Packed.check _
  proj := MonoidHom.id _
  onto := Function.surjective_id
  equal x y := agree x.val y.val
  eq_iff _ _ := (agree_iff ..).trans Subtype.ext_iff.symm
  room := by
    apply lt_of_le_of_lt (Subgroup.card_le_card_group _)
    rw [Nat.card_congr (Packed.equiv n),Nat.card_perm,Nat.card_fin]
    exact limit

end QIso.Soluble.Search
