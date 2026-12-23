import Quasigroup.RepeatAction

/-! The commutant is a full matrix algebra of degree equal to
the multiplicity of the natural module. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.MatrixModule
open Module Matrix
universe u v w
variable {K : Type u} [Field K] {A : Type v} [Ring A] [Algebra K A]
    {W : Type w} [AddCommGroup W] [Module K W] (ρ : A →ₐ[K] End K W)
    {m : ℕ} [NeZero m] (E : Matrix (Fin m) (Fin m) K ≃ₐ[K] A)

def decode (g : commutant ρ) : End K (U ρ E) :=
  (project ρ E 0).comp (g.val.comp (enter ρ E 0))

theorem left (f : End K (U ρ E)) : decode ρ E (toCentral ρ E f) = f := by
  apply LinearMap.ext
  intro u
  change project ρ E 0 (repeatMap ρ E f (enter ρ E 0 u)) = _
  rw [repeat_enter,back]

theorem right (g : commutant ρ) : toCentral ρ E (decode ρ E g) = g := by
  apply Subtype.ext
  change repeatMap ρ E (decode ρ E g) = g.val
  apply determine ρ E
  intro i u
  rw [repeat_enter]
  change enter ρ E i (project ρ E 0 (g.val (enter ρ E 0 u))) = _
  have h : matrix ρ E i 0 * g.val = g.val * matrix ρ E i 0 :=
    (tests ρ g.val).mp g.property (E (single i 0 1))
  rw [unit,← End.mul_apply,h,End.mul_apply,← unit,back]

def standard : ↥(commutant ρ) ≃ₐ[K] End K (U ρ E) :=
  (AlgEquiv.ofBijective (toCentral ρ E)
    ⟨Function.LeftInverse.injective (left ρ E),Function.RightInverse.surjective (right ρ E)⟩).symm

include E in
theorem multiplicity [Finite W] :
    finrank K W = m * CyclicMatrix.order K (commutant ρ) := by
  rw [CyclicMatrix.read_order (standard ρ E)]
  exact size ρ E

end QIso.MatrixModule
