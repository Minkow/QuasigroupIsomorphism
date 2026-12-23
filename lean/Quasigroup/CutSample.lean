import Quasigroup.CutRepresentatives
import Quasigroup.CutFree

/-! One coordinate per key is onto the full product. Any hidden kernel lies in the center if the initial rows were jointly faithful. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Cut
open Subgroup Factors Separation Moving
universe u v w z
variable {G : Type u} [Group G] {W : Type v} [Group W] {f : G →* W}
  {H U V : Subgroup G} {m n : ℕ}

open Separation.Extension
variable {I : Type w} {X : I → Type v} [∀ i, Group (X i)] (π : ∀ i, G →* X i)

variable (q : ∀ i, Component (X i)) (onto : ∀ i, Function.Surjective (π i))

structure Choice (π : ∀ i, G →* X i) (J : Finset I) : Prop where
  live : ∀ j ∈ J, scalar π j ≠ ⊤
  distinct : ∀ i ∈ J, ∀ j ∈ J, scalar π i = scalar π j → i = j
  covers : ∀ i, scalar π i ≠ ⊤ → ∃ j ∈ J, scalar π j = scalar π i

variable {J : Finset I} {π} (e : Choice π J)

def sample (π : ∀ i, G →* X i) (J : Finset I) := pack (fun i : J => π i.val)

namespace Choice

include q onto e

theorem full : Function.Surjective (sample π J) := by
  apply independent_onto (fun i : J => π i.val) (fun i => q i.val) (fun i => onto i.val)
  intro i j h
  exact Subtype.ext (e.distinct i.val i.property j.val j.property h)

omit q onto in
theorem selected {x : G} (m : x ∈ (sample π J).ker) (i : I) : x ∈ scalar π i := by
  by_cases t : scalar π i = ⊤
  · rw [t]
    trivial
  obtain ⟨j,a,b⟩ := e.covers i t
  rw [←b]
  exact ker_le_comap _ _ (MonoidHom.mem_ker.mpr (congrFun (MonoidHom.mem_ker.mp m) ⟨j,a⟩))

omit q onto in
theorem central (sep : ∀ x y, (∀ i, π i x = π i y) → x = y) :
    (sample π J).ker ≤ center G := by
  intro x h
  apply mem_center_iff.mpr
  intro y
  apply sep
  intro i
  rw [map_mul,map_mul]
  exact mem_center_iff.mp (selected e h i) _

end Choice

end QIso.Cut

