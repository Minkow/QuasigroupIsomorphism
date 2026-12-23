import Quasigroup.SmallMovePreimage

/-! A single ambient Schreier traversal with two retained sifting tables. The bound is a cap on the index, never an order bound on the intermediate group. -/
set_option autoImplicit false
namespace QIso.SmallMove
open Subgroup Short Schreier Isolation
universe u v w t
variable {G : Type u} [Group G] {W : Type v} [Group W] {π : G →* W}
  {H : Subgroup W} {T K S : List G} {n q b : ℕ}
set_option maxHeartbeats 400000

variable {X : Type w} {Y : Type t} [MulAction W X] [MulAction G Y]
  [DecidableEq X] [DecidableEq Y] (V : List Y) (m : ℕ) (A : List G)

def shortKeys := (Sims.memo V m A).selected

def cross (f : G → Bool) (n : ℕ) :=
  let B := shortKeys V m A
  let R := tour f B n
  (R, shortKeys V m (raw f B R))

variable [Finite G] [Finite Y] (base : Sims.Base (⊤ : Subgroup G) V)
    (deg : Nat.card Y ≤ m) (gen : groupOf A = ⊤)
include base deg gen

omit [Finite G] in
theorem short_gen : groupOf (shortKeys V m A) = ⊤ := by
  rw [shortKeys,Sims.chosen,Short.generates (Sims.decides deg base),gen]

theorem cross_exact {f : G → Bool} {J : Subgroup G}
    (ok : ∀ g, f g = true ↔ g ∈ J) (size : J.index ≤ n) :
    let L := cross V m A f n
    Gluing.Patch.Covers J L.1 ∧ L.1.length ≤ J.index ∧
    groupOf L.2 = J ∧ 2^L.2.length ≤ Nat.card G := by
  have a := short_gen V m A base deg gen
  have d := Sims.decides deg base
  let P := traverse a ok d le_rfl
  have h : cross V m A f n = P.lists := by
    refine Eq.trans ?_ (sweep_eq a ok d le_rfl size)
    simp only [cross,shortKeys,Sims.chosen,sweep]
  rw [h]
  refine ⟨P.cover,P.few,?_,?_⟩
  · change groupOf (P.keys.map _) = _
    rw [Sims.project,P.all,←MonoidHom.range_eq_map,range_subtype]
  · simpa only [Tour.lists,List.length_map] using P.short

end QIso.SmallMove

