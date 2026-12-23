import Quasigroup.GeometryBudget
import Quasigroup.OrbitWeight

/-! A version of the completion and record bound with the original
parameters and the original orbit sizes. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Geometry
open Finset Rank FSize
universe u v w
variable {α : Type u} [Fintype α] {Ω : Type v} [DecidableEq Ω]
    {X : Type w} [DecidableEq X] [Fintype X] {P : Table α} {A : Finset Ω}
    {s C M h : ℕ} {D : Stable A s} {i : X ↪ ↥A}

abbrev Stable.ambient (D : Stable A s) := D.marked (Nat.div_le_self s 5)
abbrev Stable.onPart (D : Stable A s) (i : X ↪ ↥A) := D.ambient.pull i

omit [DecidableEq X] in
theorem Stable.region (hc : 2 ≤ C) (size : 1000000*(p h C)^3 ≤ s)
    (big : (C*s)^(100*s) ≤ A.card) (bounded : D.Bounded C)
    (mass : A.card ≤ C^2*Fintype.card X) :
    Region D.ambient i C (b h C) (s/6) := by
  obtain ⟨_,base,_,wide⟩ := scale h C
  obtain ⟨sq,_,_⟩ := large (by omega) size
  obtain ⟨_,cut,lt⟩ := fit (by omega) size
  rw [← Fintype.card_coe] at mass big
  exact Region.from_size hc (by omega) (Nat.div_le_self _ _) base sq mass big
    (fun _ ht => Stable.small_span _ bounded (ht.trans lt))

theorem OrbitRows.completion (H : OrbitRows P D C M)
    (hc : 2 ≤ C) (size : 1000000*(p h C)^3 ≤ s)
    (big : (C*s)^(100*s) ≤ A.card) (bounded : D.Bounded C)
    (mass : A.card ≤ C^2*Fintype.card X) (raw : (D.onPart i).SeedLines h)
    (ends : FixedEnds D.ambient i C (b h C)) (bases : FixedBase D.ambient i C (b h C)) :
    ∃ B : Finset X, (D.onPart i).r B = B.card ∧ B.card+K h ≤ b h C ∧
      ∃ F : ((D.onPart i).cut B).Scene (bridge h) 64 (joint (p h C) s), F.l+2 < C^3 ∧
        ∀ Z : Finset (((D.onPart i).cut B).Code (bridge h) 64),
          (∀ c ∈ Z, F.OnPair c) → Set.InjOn (F.joint.direction ∅) ↑Z →
          Z.card ≤ A.card*C^(3*a h*(b h C+a h)) := by
  obtain ⟨hb,base,limit,wide⟩ := scale h C
  obtain ⟨_,_,win⟩ := large (by omega) size
  obtain ⟨cost,cut,lt⟩ := fit (by omega) size
  have G := Stable.region (i := i) hc size big bounded mass
  have W := H.weight (Nat.div_le_self s 5) i lt bounded
  have enough := (read_cost h C _).trans cost
  have room : b h C+2*bridge h+3 ≤ s/6 := by omega
  rw [← Fintype.card_coe]
  exact G.complete ends bases raw W (Nat.le_pow_clog (by decide : 1 < 2) C)
    (stages h C) (by omega) enough (by decide : 1 ≤ 64)
    (wide.trans win) (steps h) le_rfl hb (limit.trans win) room

end QIso.Geometry
