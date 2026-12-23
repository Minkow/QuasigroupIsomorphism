import Quasigroup.OrbitData
import Quasigroup.SourceFibres

/-! The geometric part of Theorem F, from the actual gap tests to
the completed incidence structure, before choosing coordinates. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Geometry
open Finset Rank FSize Probe
universe u v
variable {α : Type u} [Fintype α] {Ω : Type v} [DecidableEq Ω] [Fintype Ω]
    {P : Table α} {A : Finset Ω} {s C M k h : ℕ}

structure Completion (G : OrbitData P Ω C M) (A : Finset Ω) (s k h : ℕ) where
  D : Stable A s
  other : Provisional A (b h C) C
  computed : D.F = finalRows A k (b h C) C s G.root G.third other
  H : OrbitRows P D C M
  same_index : H.index = G.index
  same_root : H.root = G.root
  start : ↥A
  B : Finset ↥(D.ambient.part (2*k) start)
  free : (D.onPart (D.inject k start)).r B = B.card
  budget : B.card+K h ≤ b h C
  F : ((D.onPart (D.inject k start)).cut B).Scene (bridge h) 64 (joint (p h C) s)
  line : F.l+2 < C^3
  live : A.card ≤ 2*C^2*((D.onPart (D.inject k start)).cut B).active.card
  cap : ∀ z, (F.sources z).card ≤ C^(b h C+2)
  generated : ∀ z, (H.generated (D.inject k start) (F.sources z)).card ≤ M*C^(b h C+3)
  pairs : F.pairSet.card ≤ A.card*C^(3*a h*(b h C+a h))

namespace OrbitData
variable (G : OrbitData P Ω C M)

theorem complete_geometry {δ : ℝ} {other : Provisional A (b (10*tupleLength δ^2) C) C}
    (hc : 10 ≤ C) (ha : 0 < δ) (marker : (Fintype.card α : ℝ)^δ ≤ A.card)
    (size : 1000000*(p (10*tupleLength δ^2) C)^3 ≤ s)
    (big : (C*s)^(100*s) ≤ A.card)
    (all : G.Allows A s (tupleLength δ) (b (10*tupleLength δ^2) C) other) :
    ∃ U : Completion G A s (tupleLength δ) (10*tupleLength δ^2), U.other = other := by
  let k := tupleLength δ
  let h := 10*k^2
  have wide : 1000000*(p h C)^3 ≤ s := size
  obtain ⟨_,cost,_,cap⟩ := scale h C
  obtain ⟨sq,hs,_⟩ := FSize.large (by omega) wide
  have len : b h C+3 ≤ s/5 := by omega
  obtain ⟨D,round,bd,test,H,idx,root⟩ := G.closure hc len
    ((Nat.pow_le_pow_left cost 2).trans sq) big all
  have lo : 2 ≤ C := by omega
  obtain ⟨x,mass,raw⟩ := H.select_component lo ha marker size big bd test.neighbor
  obtain ⟨B,free,budget,F,line,bound⟩ := H.completion (h := h) (i := D.inject k x)
    lo wide big bd mass raw (test.ends_at x) (test.base_at x)
  have reg := Stable.region (i := D.inject k x) lo wide big bd mass
  have base : B.card ≤ b h C := (Nat.le_add_right _ _).trans budget
  have small : b h C+1 < s/5 := by omega
  exact ⟨⟨D,other,round,H,idx,root,x,B,free,budget,F,line,Stable.source_size reg base,
    Stable.source_cap F base small bd (by omega),H.generation_bound F base small bd (by omega),
    F.all_pairs bound⟩,rfl⟩

end OrbitData
namespace Completion
variable {G : OrbitData P Ω C M} (U : Completion G A s k h)

theorem direction_count :
    A.card ≤ 2*C^2*(U.F.originalsSet.card*C^(b h C+2)) ∧
    U.F.originalsSet.card ≤ A.card := by
  refine ⟨U.live.trans (Nat.mul_le_mul_left _ (U.F.originals_lower U.cap)),?_⟩
  exact U.F.originals_upper.trans ((Fintype.card_le_of_injective _
    (U.D.inject k U.start).injective).trans_eq (Fintype.card_coe A))

end Completion
end QIso.Geometry
