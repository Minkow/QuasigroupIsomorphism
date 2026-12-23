import Quasigroup.InnerLayerSpan
import Quasigroup.LinearClass

/-! From the small-action test for p-kernel extensions alone to the
prime and class requirements on a general soluble kernel. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Separation
open Subgroup
universe u v w
variable {G : Type u} [Group G] {H K L T : Subgroup G}

namespace Extension
variable {W : Type u} [Group W] {D : Type u} [Group D]
    {π : G →* W} {η : W →* D} {x y : G}
variable {p : ℕ} [Fact p.Prime]

variable {a : ℕ} (closed : Closed W) (test : NoSmall W p a)
include test

theorem by_order (n : ℕ) :
    ∀ {P : Type u} [Group P] [Finite P], Nat.card P = n → Perfect (⊤ : Subgroup P) →
      ∀ (f : P →* W), Function.Surjective f → IsSolvable f.ker →
        Nat.card f.ker ≤ 2^a → f.ker ≤ InnerLayer.part f → IsPGroup p f.ker := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro P _ _ e pf f sur sol size spans
    by_cases t : f.ker = ⊥
    · rw [t]; exact IsPGroup.of_bot
    obtain ⟨H,le,atom⟩ := Socle.atom_inside (inferInstance : f.ker.Normal) t
    haveI := atom.normal
    apply step le test spans pf sur size atom
    exact ih _ ((quotient_smaller atom.nonzero).trans_eq e) rfl (perfect_quotient pf H) _
      (lifted_full sur le) (lift_solvable le) ((lift_size le).trans size) (InnerLayer.span_lift le spans)

variable [Finite G] (pf : Perfect (⊤ : Subgroup G)) (f : G →* W)
    (sur : Function.Surjective f) [IsSolvable f.ker] (size : Nat.card f.ker ≤ 2^a)
include pf sur size

theorem prime_of_span (span : f.ker ≤ InnerLayer.part f) : IsPGroup p f.ker :=
  by_order test _ rfl pf f sur inferInstance size span

include closed

theorem prime_kernel : IsPGroup p f.ker :=
  prime_of_span test pf f sur size (closed.spans pf f sur)

theorem linear_kernel {N : Type*} [Fintype N] [DecidableEq N] {k : Type*} [Field k]
    [CharP k p] {m b : ℕ} (dim : Fintype.card N = 4*m)
    (g : Matrix.SpecialLinearGroup N k →* W) (onto : Function.Surjective g)
    (large : 3 ≤ m) (ratio : a*10 ≤ m^2*b) :
    IsPGroup p f.ker ∧ ClassLE f.ker (Corners.classCap b) := by
  have pg := prime_kernel closed test pf f sur size
  exact ⟨pg,Weighted.extension_class dim large ratio f sur g onto pg (closed.spans pf f sur) size⟩

end Extension
end QIso.Separation
