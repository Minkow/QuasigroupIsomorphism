import Quasigroup.TicketNames

/-! Transport the joint restrictions through a product of three solutions. The middle map is inverted on both the points and the auxiliary space. -/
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

variable {T : Layout J B s k h vy} {q : ↥L.extension ≃ ↥Z.extension}
  {g : L.selected.V ≃+ Z.selected.V}

structure Joint (L : Layout G A s k h vy) (Z : Layout J B s k h vy)
    (q : ↥L.extension ≃ ↥Z.extension) (g : L.selected.V ≃+ Z.selected.V) : Prop where
  valid : Aligned L Z q g
  tables : L.selected.labels.Preserves Z.selected.labels g.toEquiv

attribute [local irreducible] extension in
theorem Joint.symm (d : L.Joint Z q g) : Z.Joint L q.symm g.symm := by
  refine ⟨⟨L.table.iso_symm Z.table d.valid.iso,?_,?_⟩,d.tables.symm⟩
  · intro x
    simpa only [Equiv.apply_symm_apply] using (d.valid.base (q.symm x)).symm
  intro x a
  simpa only [Equiv.apply_symm_apply,AddEquiv.apply_symm_apply] using
    (d.valid.tokens (q.symm x) (g.symm a)).symm

variable {γ : Type t} [Fintype γ] {R : Table γ} {Δ : Type v} [DecidableEq Δ] [Fintype Δ]
  {N : OrbitData R Δ C M} {D : Finset Δ} {Y : Layout N D s k h vy}

attribute [local irreducible] extension in
theorem Joint.trans {r : ↥Z.extension ≃ ↥Y.extension} {b : Z.selected.V ≃+ Y.selected.V}
    (d : L.Joint Z q g) (e : Z.Joint Y r b) : L.Joint Y (q.trans r) (g.trans b) :=
  ⟨⟨L.table.iso_trans Z.table Y.table d.valid.iso e.valid.iso,
    fun x => (d.valid.base x).trans (e.valid.base (q x)),
    fun x a => (d.valid.tokens x a).trans (e.valid.tokens (q x) (g a))⟩,
   ⟨fun a => (d.tables.unary a).trans (e.tables.unary (g a)),
    fun a b => (d.tables.binary a b).trans (e.tables.binary (g a) (g b))⟩⟩

end Layout

end QIso.Geometry

