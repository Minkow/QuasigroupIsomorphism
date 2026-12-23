import Quasigroup.AdicDigit

/-! Every consecutive layer of the induced filtration is an
equivariant subquotient of the original prime-field permutation module. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Adic
open Tensor Gluing
universe u v w r
variable {G : Type u} [Group G] {I : Type w}
    {X : Type v} [AddCommGroup X] {Y : Type r} [AddCommGroup Y]
    {p n e j : ℕ}

variable {R : Type v} [AddCommGroup R]
    (σ : G →* Equiv.Perm I)

variable [DistribMulAction G Y] (f : ℤ →+ R) (onto : Function.Surjective f)
    (p j : ℕ)

include onto in
def readLayer (U : letI := perm σ R; Section G (I → R) Y)
    (low : letI := perm σ R; depth (I → R) p (j+1) ≤ U.kernel)
    (high : letI := perm σ R; U.domain ≤ depth (I → R) p j) :
    letI := perm σ (ZMod p); Section G (I → ZMod p) Y := by
  letI := perm σ R
  letI := perm σ (ZMod p)
  refine {
    rel := fun x y => ∃ z, reduce p z = x ∧ U.rel (digit f p j z) y
    zero := ⟨0,map_zero _,by rw [map_zero]; exact U.zero⟩
    sub := ?_
    equiv := ?_
    unique := ?_
    onto := ?_ }
  · rintro _ _ _ _ ⟨z,rfl,h⟩ ⟨w,rfl,k⟩
    exact ⟨z-w,map_sub ..,by rw [map_sub]; exact U.sub h k⟩
  · rintro g _ _ ⟨z,rfl,h⟩
    exact ⟨z ∘ σ g⁻¹,rfl,U.equiv g h⟩
  · rintro _ _ _ ⟨z,e,h⟩ ⟨w,d,k⟩
    exact (U.congruent h k).mp (low (visible f (e.trans d.symm)))
  intro y
  obtain ⟨x,h⟩ := U.onto y
  obtain ⟨z,rfl⟩ := read f onto (high (show x ∈ U.domain from ⟨_,h⟩))
  exact ⟨_,z,rfl,h⟩

include onto in
def source (S : letI := perm σ R; Section G (I → R) Y) :
    letI := perm σ R
    letI := perm σ (ZMod p)
    letI := layerAct S p j
    Section G (I → ZMod p) (Layer S p j) := by
  letI := perm σ R
  letI := perm σ (ZMod p)
  letI := layerAct S p j
  let h := stable G (I → R) p (j+1)
  let k := stable G (I → R) p j
  letI := Section.layerAct h k
  let r := step (I → R) p j
  let T := readLayer σ f onto p j (Section.layer h k)
    (Section.kernel_eq h k r).symm.le (Section.domain_eq h k).le
  exact T.trans (Section.pass h k S r)

end QIso.Adic
