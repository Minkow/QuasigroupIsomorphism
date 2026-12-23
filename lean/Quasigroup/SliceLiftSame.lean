import Quasigroup.SliceLiftTriple
import Quasigroup.SliceLiftAssign
import Quasigroup.CoverEndpoint

/-! The defining-characteristic tests in the pullback. The three slots may occupy one, two, or three rows. Their lifts and the test identity are chosen before the coefficient group. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.SliceLift
open Separation Planes.PlanarSL Cross
universe u
variable {ι : Type u} {W : ι → Type u} [∀ i, Group (W i)] {pn : ι → ℕ}
    {a b p : ℕ} [Fact p.Prime] (D : ∀ i, InnerLayer.Test (W i) (pn i) a b)
    (large : 256*(b+1)^3 < a) (idx : Fin 3 → ι)
attribute [local instance] InnerLayer.Test.field InnerLayer.Test.char
set_option maxHeartbeats 940000

open Separation.Cover Subgroup
variable {G : Type u} [Group G] {C : ι → Type u} [∀ i, Group (C i)]
    {π : G →* ∀ i, C i} {z : ∀ i, W i →* C i}
    (d : Atlas π z pn a b)
variable [Finite G] [Fintype ι] [∀ i, Finite (W i)]
def first (a : ℕ) : Fin (width a) := ⟨0,lt_of_lt_of_le (by decide : 0 < 3) (width_spec a).1⟩

abbrev letter (p a : ℕ) [Fact p.Prime] (j : Fin 3) :=
  letters (ZMod p) p (first a) j

structure Same (d : Atlas π z pn a b) (idx : Fin 3 → ι) (p : ℕ) [Fact p.Prime] where
  t : Fin 3 → square π z
  pos : ∀ j, t j ∈ localGroup π z (idx j)
  at_slot : ∀ j, up π z (t j) = distribute D large idx p (letter p a j)
  comm : ∀ i j, Commute (t i) (t j)
  order : ∀ i, (t i)^period p = 1
  test : Screen.{u,u} (back π z ∘ t) p a

theorem same (hit : ∀ j, pn (idx j) = p) : Nonempty (Same D large d idx p) := by
  let s := Finset.univ.filter (fun i => pn i = p)
  have mem (i) : i ∈ s ↔ pn i = p := by simp [s]
  have h : ∀ j, idx j ∈ s := fun j => (mem _).mpr (hit j)
  have pg (i) (m : i ∈ s) :
      IsPGroup p (localGroup π z i ⊓ (up π z).ker : Subgroup (square π z)) := by
    rw [←(mem i).mp m]
    exact d.radical i
  have l := (width_spec a).1
  let j : Fin (width a) := ⟨1,by omega⟩
  let k : Fin (width a) := ⟨2,by omega⟩
  have x : first a ≠ j := by intro e; have he := congrArg Fin.val e; simp [first,j] at he
  have y : k ≠ first a := by intro e; have he := congrArg Fin.val e; simp [first,k] at he
  have w : k ≠ j := by intro e; have he := congrArg Fin.val e; simp [j,k] at he
  have room : 2*a < Fintype.card (Fin (width a)) ^ 3 := by
    rw [Fintype.card_fin]; exact (width_spec a).2
  obtain ⟨t,f,g,u,v,r⟩ := triple (components (up_sur π z d.full) d.perfect (stage π z))
    pg (back π z) (distribute D large idx p)
    (fun v i m => outside D large idx v i (mt (mem i).mpr m)) idx h
    (off D large idx (first a)) x y w room
  exact ⟨⟨t,f,g,u,v,r⟩⟩

end QIso.SliceLift

