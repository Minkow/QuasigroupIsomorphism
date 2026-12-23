import Quasigroup.TicketGuard

/-! A single designated target point locates each whole final block. The point set and the set of old names are transported by the same witness. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Geometry
open Finset Rank Probe FSize Parameters
universe u v w t
variable {α : Type u} {β : Type w} [Fintype α] [Fintype β]
  {P : Table α} {Q : Table β} {Ω Γ : Type v} [DecidableEq Ω] [DecidableEq Γ] [Fintype Ω] [Fintype Γ]
  {A : Finset Ω} {B : Finset Γ} {s k h C M : ℕ}
  {G : OrbitData P Ω C M} {J : OrbitData Q Γ C M} {vy : VeblenYoung.{v}}

namespace Layout
variable {L U : Layout G A s k h vy} {Z : Layout J B s k h vy}
variable {δ : Type t} (a : α → δ) (b : β → δ)

open Equiv

def pixels (L : Layout G A s k h vy) (v : G.Valid) (x : ↥L.extension) : Set δ :=
  {w | ∃ y : ↥L.extension, (L.family v).E x y ∧ a y.val = w}

attribute [local irreducible] extension in
theorem Readout.pixels {e : α ≃ β} {j : Ω ≃ Γ} {f : Perm δ} (h : L.Readout Z e)
    (onPoints : ∀ x, b (e x) = f (a x))
    (onNames : ∀ i, j (G.index i) = J.index (e i))
    (v : G.Valid) (u : J.Valid) (x : ↥L.extension) :
    ∃ y : ↥Z.extension, (L.portion v x).image j = Z.portion u y ∧
      f ∈ (Follow.Guard.color (L.pixels a v x) (Z.pixels b u y)).accepts := by
  obtain ⟨y,t,r⟩ := h.portion onNames v u x
  obtain ⟨q,g,d,h,_⟩ := h
  have s : y = q x := Subtype.ext (t.trans (d x).symm)
  subst y
  refine ⟨q x,r,?_⟩
  intro w
  change (∃ i, (L.family v).E x i ∧ a i.val = w) ↔
    ∃ i, (Z.family u).E (q x) i ∧ b i.val = f w
  apply Equiv.exists_congr q
  intro i
  rw [(h.transported v u).labels,d,onPoints,f.injective.eq_iff]

end Layout

end QIso.Geometry

