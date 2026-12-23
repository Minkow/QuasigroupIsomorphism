import Quasigroup.TranslationSeries
import Quasigroup.CoupledNames
import Quasigroup.WeightSplit

/-! The action on the final positions is determined by the quotient
map to a product. There is no choice of complements in the source. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Shifts
open Short Schreier Glue
universe u v w s
variable {G : Type u} [Group G]

namespace Board
variable {H N : Subgroup G} {b : Board G} {e : ℕ}

variable {F C : Type u} [Group F] [Group C] (π : G →* F × C)
    (onto : Function.Surjective π) (kernel : π.ker ≤ N) (fix : b.Fixed N)

include onto kernel fix
theorem descends : ∃ ρ : F × C →* Equiv.Perm b.X, ∀ g, ρ (π g) = MulAction.toPermHom G b.X g :=
  Factors.descend _ π onto (fun g m => MonoidHom.mem_ker.mpr (Equiv.ext (fix g (kernel m))))

omit onto kernel fix in
def byLeft (ρ : F × C →* Equiv.Perm b.X) : MulAction F b.X :=
  MulAction.compHom b.X (ρ.comp (MonoidHom.inl F C))

omit onto kernel fix in
def byRight (ρ : F × C →* Equiv.Perm b.X) : MulAction C b.X :=
  MulAction.compHom b.X (ρ.comp (MonoidHom.inr F C))

def splitAction : let ρ := (descends π onto kernel fix).choose
    letI := byLeft (b := b) ρ
    letI := byRight (b := b) ρ
    Coupled.Action G F C b.X := by
  let ρ := (descends π onto kernel fix).choose
  letI := byLeft (b := b) ρ
  letI := byRight (b := b) ρ
  refine ⟨(MonoidHom.fst F C).comp π,(MonoidHom.snd F C).comp π,?_,?_⟩
  · intro g y
    change MulAction.toPermHom G b.X g y = ρ ((π g).1,1) (ρ (1,(π g).2) y)
    rw [←Equiv.Perm.mul_apply,←map_mul,show ((π g).1,1)*(1,(π g).2) = π g by simp]
    rw [show ρ (π g) = _ from (descends π onto kernel fix).choose_spec g]
  intro f c y
  change ρ (f,1) (ρ (1,c) y) = ρ (1,c) (ρ (f,1) y)
  rw [←Equiv.Perm.mul_apply,←Equiv.Perm.mul_apply,←map_mul,←map_mul]
  simp

end Board
end QIso.Shifts
