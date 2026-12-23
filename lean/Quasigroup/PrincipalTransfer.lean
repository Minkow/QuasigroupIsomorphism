import Quasigroup.PrincipalCocycle
import Quasigroup.GeneratorEquations

/-! Transfer of coboundaries along equivariant maps. The map
from the coefficient module need not be onto to obtain the
generator equations used by the form solver. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Gluing.Patch
open Moving Module
universe u v w i
variable {p : ℕ} [Fact p.Prime] {G : Type u} [Group G]
    {V : Type v} [AddCommGroup V] [DistribMulAction G V] (P : Patch G V)

variable {W : Type w} [AddCommGroup W] [DistribMulAction G W]

def HOneZero (G V : Type*) [Group G] [AddCommGroup V] [DistribMulAction G V] :=
  ∀ P : Patch G V, P.Principal

def compose (f : V →+ W) (eqv : ∀ (g : G) v, f (g • v) = g • f v) : Patch G W :=
  fromFunction (fun g => f (P.error g)) (by
    intro a b
    dsimp only
    rw [P.cocycle,map_add,eqv])

theorem compose_error (f : V →+ W) (eqv : ∀ (g : G) v, f (g • v) = g • f v) (x : G) :
    (P.compose f eqv).error x = f (P.error x) := fromFunction_value _ _ _

theorem HOneZero.pull (h : HOneZero G W) (f : V ≃+ W)
    (eqv : ∀ (g : G) v, f (g • v) = g • f v) : HOneZero G V := by
  intro Q
  obtain ⟨w,e⟩ := h (Q.compose f.toAddMonoidHom eqv)
  refine ⟨f.symm w,fun g => f.injective ?_⟩
  rw [map_sub,eqv,f.apply_symm_apply,←e,Q.compose_error]
  rfl

theorem HOneZero.equations (h : HOneZero G W) (S : List G) (gen : Short.groupOf S = ⊤)
    (f : V →+ W) (eqv : ∀ (g : G) v, f (g • v) = g • f v) :
    ∃ z, P.Equations S f z := by
  obtain ⟨z,e⟩ := h (P.compose f eqv)
  exact ⟨z,gen,fun g _ => ⟨eqv g,(P.compose_error f eqv g).symm.trans (e g)⟩⟩

theorem HOneZero.product {J : Type i} {U : J → Type w}
    [∀ j, AddCommGroup (U j)] [∀ j, DistribMulAction G (U j)]
    (h : ∀ j, HOneZero G (U j)) : HOneZero G (∀ j, U j) := by
  intro Q
  let R (j : J) := Q.compose (Pi.evalAddMonoidHom U j) (fun _ _ => rfl)
  have good (j : J) : (R j).Principal := h j _
  refine ⟨fun j => (good j).choose,fun g => funext fun j => ?_⟩
  exact (Q.compose_error (Pi.evalAddMonoidHom U j) (fun _ _ => rfl) g).symm.trans
    ((good j).choose_spec g)

end QIso.Gluing.Patch
