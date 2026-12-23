import Quasigroup.SiftPrefix
import Quasigroup.PrimeCap

/-! An entry in a completed table represents one image at the current level. Insert the implicit identity before discarding repeated images. -/
set_option autoImplicit false
namespace QIso.OrbitNumbers
open Short Sims Schreier
universe u v
variable {G : Type u} [Group G] {X : Type v} [MulAction G X] [DecidableEq X]
    {H : Subgroup G} {S T : List G} {U : List X} {x : X} {b : ℕ}
set_option maxHeartbeats 550000

theorem exact_set (base : Base H (x::U)) (le : groupOf T ≤ H) (cl : Closed (x::U) T) :
    ↑(images x ((1:G)::T)) = MulAction.orbit (groupOf T) x := by
  ext y
  rw [Finset.mem_coe,images,List.mem_toFinset,List.mem_map,MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨t,m,rfl⟩
    exact ⟨⟨t,entry m⟩,rfl⟩
  · rintro ⟨g,rfl⟩
    have e := complete base le cl g.val g.property
    cases h : lookup x T g.val with
    | none => simp [sift,h] at e
    | some t =>
      have q := List.find?_some h
      exact ⟨t,(found h).1,show t • x = g.val • x from of_decide_eq_true q⟩

theorem orbit_card (base : Base H (x::U)) (le : groupOf T ≤ H) (cl : Closed (x::U) T) :
    (images x ((1:G)::T)).card = Nat.card (MulAction.orbit (groupOf T) x) := by
  rw [←exact_set base le cl,Nat.card_eq_fintype_card]
  exact (Fintype.card_coe (images x ((1:G)::T))).symm

omit [DecidableEq X] in
def stab (H : Subgroup G) (x : X) :
    ↥(MulAction.stabilizer H x) ≃ ↥(H ⊓ stabilizes x) where
  toFun a := ⟨a.val.val,a.val.property,a.property⟩
  invFun a := ⟨⟨a.val,a.property.1⟩,a.property.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem factored (base : Base H (x::U)) (le : groupOf T ≤ H) (cl : Closed (x::U) T) :
    (images x ((1:G)::T)).card * Nat.card ↥(groupOf (below x T)) = Nat.card ↥(groupOf T) := by
  rw [orbit_card base le cl,lower base le cl,←Nat.card_congr (stab (groupOf T) x),
    ←Nat.card_prod]
  exact Nat.card_congr (MulAction.orbitProdStabilizerEquivGroup (groupOf T) x)

end QIso.OrbitNumbers

