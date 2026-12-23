import Quasigroup.SettledProbes

/-! Only the stated fibre bounds on the original orbit names and
their three-place relation are needed to start the argument. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Geometry
open Finset Rank Probe
universe u v
variable {α : Type u} [Fintype α] {Ω : Type v} [DecidableEq Ω] [Fintype Ω]
    {P : Table α} {A : Finset Ω} {s C M k b : ℕ}

def Occurs (P : Table α) (f : α → Ω) (i j t : Ω) :=
  ∃ x y, f x = i ∧ f y = j ∧ f (P.mul x y) = t

structure OrbitData (P : Table α) (Ω : Type v) [DecidableEq Ω] [Fintype Ω] (C M : ℕ) where
  index : α → Ω
  root : Ω
  positive : 0 < M
  low : ∀ z, M ≤ (fibre index z).card
  high : ∀ z, (fibre index z).card ≤ C*M
  prod : ∀ i j, (univ.filter (Occurs P index i j)).card ≤ C
  left : ∀ j t, (univ.filter (fun i => Occurs P index i j t)).card ≤ C
  right : ∀ i t, (univ.filter (fun j => Occurs P index i j t)).card ≤ C

namespace OrbitData
variable (G : OrbitData P Ω C M)

def third (i j : Ω) : Finset Ω :=
  (univ.filter (Occurs P G.index i j)) ∪
    (univ.filter (fun a => Occurs P G.index a i j)) ∪
    (univ.filter (fun a => Occurs P G.index i a j))

theorem width (i j : Ω) : (G.third i j).card ≤ 3*C :=
  (card_union_le _ _).trans ((Nat.add_le_add
    ((card_union_le _ _).trans (Nat.add_le_add (G.prod i j) (G.left i j))) (G.right i j)).trans_eq
    (by omega))

def Allows (A : Finset Ω) (s k b : ℕ) (other : Provisional A b C) :=
  Checks A k b C s G.root G.third other

theorem closure {other : Provisional A b C} (hc : 10 ≤ C) (len : b+3 ≤ s/5)
    (room : (b+3)^2 ≤ s) (big : (C*s)^(100*s) ≤ A.card) (all : G.Allows A s k b other) :
    ∃ D : Stable A s, D.F = finalRows A k b C s G.root G.third other ∧ D.Bounded C ∧ Passed D.ambient k b C ∧
      ∃ H : OrbitRows P D C M, H.index = G.index ∧ H.root = G.root := by
  obtain ⟨D,round,bd,pass,zero,hit⟩ := settled hc len room big G.width all
  have forward (S : Finset Ω) (small : S.card ≤ s) (x y : α)
      (a : G.index x ∈ D.F S) (b : G.index y ∈ D.F S) :
      G.index (P.mul x y) ∈ D.F S :=
    hit S small _ a _ b (mem_union_left _ (mem_union_left _ (mem_filter.mpr
      ⟨mem_univ _,x,y,rfl,rfl,rfl⟩)))
  have left (S : Finset Ω) (small : S.card ≤ s) (x y : α)
      (a : G.index y ∈ D.F S) (b : G.index (P.mul x y) ∈ D.F S) :
      G.index x ∈ D.F S :=
    hit S small _ a _ b (mem_union_left _ (mem_union_right _ (mem_filter.mpr
      ⟨mem_univ _,x,y,rfl,rfl,rfl⟩)))
  have right (S : Finset Ω) (small : S.card ≤ s) (x y : α)
      (a : G.index x ∈ D.F S) (b : G.index (P.mul x y) ∈ D.F S) :
      G.index y ∈ D.F S :=
    hit S small _ a _ b (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,x,y,rfl,rfl,rfl⟩))
  exact ⟨D,round,bd,pass,⟨G.index,G.root,G.positive,G.low,G.high,fun S _ => zero S,forward,left,right⟩,
    rfl,rfl⟩

end OrbitData
end QIso.Geometry
