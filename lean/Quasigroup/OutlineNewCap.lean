import Quasigroup.OutlineWitness
import Quasigroup.OutlineSilent

/-! Joint kernel estimate on the actual ambient subgroup. Only the new layer acting trivially on its matrix is charged to the batch actions. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Outline
open Geometry Glue Finset Equiv
universe u v w t
variable {α β γ V W Y : Type u} [Fintype α] [Fintype β] [Fintype γ]
  {P : Table α} {Q : Table β} {R : Table γ}
variable [Add V] [Add W] [Add Y] {A : Profile P V} {B : Profile Q W} {C : Profile R Y}
  {d : A.Names ≃ B.Names} {g : V ≃+ W}
variable {e : α ≃ β} {b : A.Root ≃ B.Root}
variable {D : Gate A.Root B.Root}
open Follow
variable {δ : Type u} [Fintype δ] {M N : Table δ} {H H' : Stage M} {K K' : Stage N}
  {f r : Perm δ}
namespace Place
variable (a : Place A H H') (t : Place B K K') (o : Sheet H K)
open Carry Factors
variable {v : Sheet H' K'} (y : Hit v) {n k : ℕ}
variable {o} (x : Hit o) (le : v.data.read.accepts ⊆ o.data.read.accepts)
  (h : a.Proved t v)
  (small : ∀ x, Small P ↑A.H.S A.part.E (2^k*A.H.S.card) x)
  (ambient : Fintype.card δ ≤ n)

abbrev residual := (x.prev y le).ker ⊓ (a.witness t y h).silent

omit [Fintype β] [Fintype δ] in
theorem unchanged (p : a.residual t y x le h) (u : α) (i : u ∈ A.H.S) :
    a.domain y p.val u = u := by
  apply a.i.injective
  rw [a.intern]
  exact x.prev_fixed y le ⟨p.val,p.property.1⟩ _ (a.old ⟨u,(A.name_zero u).mpr i⟩)

include small ambient in
omit [Fintype β] in
theorem new_cap : Cap ↥(a.residual t y x le h) ((k:ℝ)*Real.logb 2 n) := by
  let D := a.residual t y x le h
  exact Outline.cap ((a.domain y).comp D.subtype) ((a.domain_faithful y).comp D.subtype_injective)
    (fun p => a.dom_iso y p.val) (a.unchanged t y x le h)
    (fun p => a.names_fixed t y h p.property.2) small
    ((Fintype.card_le_of_injective a.i a.i.injective).trans ambient)

include small ambient in
omit [Fintype β] in
theorem keep_cap {Γ : Type u} [Group Γ] (D : Carry.Cover x.group Γ)
    (old : Cap D.silent ((k:ℝ)*Real.logb 2 n)) :
    Cap (D.adjoin (x.prev y le) (a.witness t y h)).silent ((k:ℝ)*Real.logb 2 n) :=
  D.adjoin_cap _ _ old (a.new_cap t y x le h small ambient)

end Place

end QIso.Outline

