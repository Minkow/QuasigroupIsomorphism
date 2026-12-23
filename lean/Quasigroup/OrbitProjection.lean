import Quasigroup.KernelCount

/-! Coordinates of an orbit decomposition commute with every operator
that permutes the summands, even if that operator is not invertible. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Soluble.Linear
open Cross Tensor
universe u v w z
variable {G : Type u} [Group G] {M : Type v} [AddCommGroup M]
    {I : Type w} {H : Subgroup G} {ρ : Rep G M} {N : ℕ}

variable [Finite M] {U : AddSubgroup M}

namespace OrbitSum
open Family
variable (s : OrbitSum ρ U)

def parts := (AddEquiv.ofBijective (assemble ρ U) s.bijective).symm

def proj (i : Family ρ U) := (Pi.evalAddMonoidHom (fun j : Family ρ U => ↥(slot j)) i).comp
    s.parts.toAddMonoidHom

theorem read (x : M) : assemble ρ U (s.parts x) = x :=
  (AddEquiv.ofBijective (assemble ρ U) s.bijective).apply_symm_apply x

theorem coordinates (f : AddMonoid.End M) (e : Equiv.Perm (Family ρ U))
    (ok : ∀ i, ∀ x ∈ slot i, f x ∈ slot (e i)) (x : M) (i : Family ρ U) :
    (s.proj (e i) (f x)).val = f (s.proj i x).val := by
  let y : ∀ j : Family ρ U, slot j := fun j =>
    ⟨f (s.proj (e.symm j) x).val, by
      have m := ok (e.symm j) _ (s.proj (e.symm j) x).property
      rwa [e.apply_symm_apply] at m⟩
  have val (k : Family ρ U) : (y (e k)).val = f (s.proj k x).val := by
    change f (s.proj (e.symm (e k)) x).val = _
    rw [e.symm_apply_apply]
  have q : s.parts (f x) = y := by
    apply s.bijective.1
    rw [s.read]
    change f x = ∑ j, (y j).val
    rw [←Equiv.sum_comp e (fun j => (y j).val)]
    simp only [val]
    rw [←map_sum]
    exact congrArg f (s.read x).symm
  exact (congrArg (fun y' : ∀ j : Family ρ U, slot j => (y' (e i)).val) q).trans (val i)

theorem translate (g : G) (x : M) (i : Family ρ U) :
    (s.proj (g • i) (act ρ g x)).val = act ρ g (s.proj i x).val :=
  s.coordinates _ (MulAction.toPermHom G _ g) (fun _ _ m => moved _ _ m) x i

include s in
theorem positive_slot (i : Family ρ U) : Nontrivial (slot i) := by
  apply (AddSubgroup.nontrivial_iff_ne_bot _).mpr
  intro eq
  obtain ⟨g,rfl⟩ := reach i
  apply s.positive
  apply bot_unique
  intro x m
  have h : act ρ g x ∈ slot (g • first ρ U) := moved _ _ m
  rw [eq,AddSubgroup.mem_bot] at h
  exact AddSubgroup.mem_bot.mpr (by simpa only [undo,map_zero] using congrArg (act ρ g⁻¹) h)

end OrbitSum

end QIso.Soluble.Linear
