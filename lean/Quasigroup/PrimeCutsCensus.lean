import Quasigroup.PrimeCutsCharges
import Quasigroup.PrimeCutsPass

/-! The compressed computation returns a cover and ambient words for the restricted subgroup. Bound all representative-list reads in its local preprocessing, coset search, and two global generator filters. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.PrimeCuts
open Module Subgroup Tensor Tensor.Problem Clifford Finest Isolation
universe u v w
variable {G : Type u} [Group G] {l a b c : ℕ}
set_option synthInstance.maxHeartbeats 125000
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 900000

open Short Schreier
variable {I : Type u} [Fintype I] {D : I → Input G}
    [∀ i, DecidableEq (D i).V] {q : ℕ}
    (b : ∀ i, (D i).Basis) (S : ∀ i, List (D i).X)
    (vol : volume D ≤ 2^a)
variable {order : List I} (all : ∀ i, i ∈ order) (unique : order.Nodup)

variable [Finite G] {Y : Type v} [MulAction G Y] [Finite Y] [DecidableEq Y]
  (V : List Y) (m : ℕ) (M : List G) {n r s : ℕ}
  (base : Sims.Base (⊤ : Subgroup G) V) (degree : Nat.card Y ≤ m)
  (gen : groupOf M = ⊤) (size : Nat.card G ≤ 2^q)
  (B : ∀ i, (D i).Answer l) (localGen : ∀ i, groupOf (S i) = (B i).cut.domain)
  (len : ∀ i, (S i).length ≤ s) (idx : (joint (projections D B)).index ≤ r)
  (cap : r ≤ n)

def readBudget (a q s v m len r : ℕ) :=
  Sims.allowance a (a*2^a) q s + passBound v m q len r (a*(2*(a*2^a)+1))

def census (D : I → Input G) [∀ i, DecidableEq (D i).V] (order : List I)
    (points : ∀ i, List (D i).V) (T : ∀ i, List (D i).X)
    (V : List Y) (m : ℕ) (M : List G) (n : ℕ) :=
  let F := cached D order points T
  preload D order points T + passReads V m M (ask D F) (fileReads D F) n

include all unique vol base degree gen size localGen len idx cap

theorem counted :
    let points := basisData D b
    let z := fast D order points S V m M n
    let H := joint (projections D B)
    Gluing.Patch.Covers H z.1 ∧ z.1.length ≤ r ∧
    groupOf z.2 = H ∧ 2^z.2.length ≤ Nat.card G ∧
    census D order points S V m M n ≤ readBudget a q s V.length m M.length r := by
  have eq := answer D order S B b all localGen
  have yes := Sims.decides degree base
  have e : groupOf (trimList V m M) = ⊤ := (Short.generates yes _).trans gen
  have z := sweep_eq e eq yes idx cap
  have out : fast D order (basisData D b) S V m M n =
      (traverse e eq yes idx).lists := (fast_eq D order S V m M b n).trans z
  dsimp only
  rw [out]
  let p := traverse e eq yes idx
  refine ⟨p.cover,p.few,?_,?_,?_⟩
  · change groupOf (p.keys.map _) = _
    rw [Sims.project,p.all,← MonoidHom.range_eq_map,range_subtype]
  · simpa only [Tour.lists,List.length_map] using p.short
  · have h : ∀ x, ask D (cached D order (basisData D b) S) x = true ↔
        x ∈ joint (projections D B) := by rw [same_query]; exact eq
    exact Nat.add_le_add (prepare_all b S vol all unique size len)
      (pass_bound V m M base degree gen size h (cached_query b S vol all unique) idx cap)

end QIso.PrimeCuts

