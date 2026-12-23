import Quasigroup.PrimeCutsList
import Quasigroup.IsolationConcrete

/-! An executable entry for the simultaneous traversal. The data consist of bases, generator lists, an index bound and the original faithful action. No subgroup membership oracle is passed. -/
set_option autoImplicit false
namespace QIso.PrimeCuts
open Module Subgroup Tensor Tensor.Problem Clifford Finest Isolation
universe u v w
variable {G : Type u} [Group G] {l a b c : ℕ}
set_option synthInstance.maxHeartbeats 125000
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 900000

open Short Schreier
variable {I : Type u} (D : I → Input G)
  [∀ i, DecidableEq (D i).V] (order : List I)
  (points : ∀ i, List (D i).V) (S : ∀ i, List (D i).X)
variable {Y : Type v} [MulAction G Y] [DecidableEq Y] (V : List Y) (m : ℕ) (A : List G)

def trimList (V : List Y) (m : ℕ) (A : List G) : List G := select (Sims.member V m) A

def fetch (n : ℕ) : List G × List G :=
  let F := compile D order points S
  let T := trimList V m A
  sweep (ask D F) T (Sims.member V m) n

variable [Finite G] [Finite Y] (base : Sims.Base (⊤ : Subgroup G) V)
  (degree : Nat.card Y ≤ m) (gen : groupOf A = ⊤)
include base degree gen

theorem consistent {q : ℕ} (cap : Nat.card G ≤ 2^q) :
    (trimList V m A).Sublist A ∧ groupOf (trimList V m A) = ⊤ ∧
      (trimList V m A).length ≤ q := by
  have f := Sims.decides degree base
  refine ⟨Short.contained _ _,(Short.generates f A).trans gen,?_⟩
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  apply (Short.short f A).trans
  exact (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective).trans cap

variable (B : ∀ i, (D i).Answer l)
    (b : ∀ i, (D i).Basis) (all : ∀ i, i ∈ order)
    (localGen : ∀ i, groupOf (S i) = (B i).cut.domain)
    {n : ℕ} (room : (joint (projections D B)).index ≤ n)
include all localGen room

theorem concrete :
    Gluing.Patch.Covers (joint (projections D B)) (fetch D order (basisData D b) S V m A n).1 ∧
    (fetch D order (basisData D b) S V m A n).1.length ≤ n ∧
    groupOf (fetch D order (basisData D b) S V m A n).2 = joint (projections D B) ∧
    2^(fetch D order (basisData D b) S V m A n).2.length ≤ Nat.card G := by
  have yes := Sims.decides degree base
  have h : groupOf (trimList V m A) = ⊤ := (Short.generates yes A).trans gen
  let F := traverse h (answer D order S B b all localGen) yes room
  have e : fetch D order (basisData D b) S V m A n = F.lists :=
    sweep_eq h (answer D order S B b all localGen) yes room le_rfl
  rw [e]
  refine ⟨F.cover,F.few,?_,?_⟩
  · change groupOf (F.keys.map _) = _
    rw [Sims.project,F.all,←MonoidHom.range_eq_map,range_subtype]
  · simpa only [Tour.lists,List.length_map] using F.short

end QIso.PrimeCuts

