import Quasigroup.NameSeedDirect

/-! Freeze the particular plan obtained by the name solver. Only the later derivation of the single-batch and gluing procedure is left abstract here. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.NameSeed
open Equiv Short Schreier Glue Geometry Outline NameLift NameRounds Carry Clifford
universe u v w t
variable {α β δ : Type u} [Fintype α] [Fintype β] [Fintype δ]
    {P : Table α} {Q : Table β} {M N : Table δ} {H H' : Stage M} {K K' : Stage N}
    {n c : ℕ} {ε : ℝ}
set_option maxHeartbeats 5100000
set_option synthInstance.maxSize 17600
set_option synthInstance.maxHeartbeats 345000
open Follow
variable {V W : Type u} [Add V] [Add W] [Finite V] 
    {A : Profile P V} {B : Profile Q W} {D : Gate A.Root B.Root}
    {k l m : ℕ} (small : ∀ x, Small P ↑A.H.S A.part.E (2^k*A.H.S.card) x)
    (lim : Fintype.card α ≤ 2^l)

variable (ink : Follow.Ink δ) (i : α → δ) (j : β → δ) (h : Combined A B D m n)

def inside : Outline.Run ink i j A B D small lim :=
  let p := h.p
  let t := p.base.derive (source ink i) small Q (target ink j) p.origin lim (le_refl 3)
  ⟨p,t.choose,t.choose_spec.choose,t.choose_spec.choose_spec⟩

omit [Fintype δ] in
theorem fixed : (inside small lim ink i j h).p = h.p := rfl

end QIso.NameSeed

