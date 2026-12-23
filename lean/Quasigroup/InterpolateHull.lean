import Quasigroup.SamplerResult

/-! Compute a subgroup by adjoining one cyclic interval per input. No group decomposition is used. -/
set_option autoImplicit false
namespace QIso.Interpolate
open Finset Sampler
universe u v w t
variable {X : Type u} [AddCommGroup X] [DecidableEq X] [Fintype X]

def gen (s : List X) : AddSubgroup X := AddSubgroup.closure {x | x ∈ s}

omit [Fintype X] [DecidableEq X] in
theorem member {x : X} {s : List X} (h : x ∈ s) : x ∈ gen s :=
  AddSubgroup.subset_closure h

omit [Fintype X] [DecidableEq X] in
theorem cons_gen (x : X) (s : List X) :
    gen (x::s) = AddSubgroup.closure {x} ⊔ gen s := by
  unfold gen
  rw [← AddSubgroup.closure_union]
  congr 1
  ext
  simp

omit [DecidableEq X] in
theorem residue (x : X) (j : ℤ) :
    ∃ t : ZMod (Fintype.card X), t.val • x = j • x := by
  letI := AddCommGroup.zmodModule (annihilates (X := X))
  refine ⟨↑j,?_⟩
  rw [← Nat.cast_smul_eq_nsmul (ZMod (Fintype.card X)),ZMod.natCast_zmod_val,
    Int.cast_smul_eq_zsmul]

def hull : List X → Finset X
  | [] => {0}
  | x::s =>
    let U := hull s
    univ.biUnion fun t : ZMod (Fintype.card X) => U.image fun y => t.val • x + y

theorem hull_iff (s : List X) (u : X) : u ∈ hull s ↔ u ∈ gen s := by
  induction s generalizing u with
  | nil => simp [hull,gen]
  | cons x s ih =>
    rw [cons_gen,AddSubgroup.mem_sup,hull]
    simp only [mem_biUnion,mem_univ,true_and,mem_image,ih,
      AddSubgroup.mem_closure_singleton]
    constructor
    · rintro ⟨t,y,hy,rfl⟩
      exact ⟨_,⟨(t.val:ℤ),by rw [natCast_zsmul]⟩,y,hy,rfl⟩
    rintro ⟨_,⟨j,rfl⟩,y,hy,rfl⟩
    obtain ⟨t,ht⟩ := residue x j
    exact ⟨t,y,hy,by rw [ht]⟩

theorem hull_size (s : List X) : (hull s).card ≤ Fintype.card X :=
  card_le_univ _

end QIso.Interpolate

