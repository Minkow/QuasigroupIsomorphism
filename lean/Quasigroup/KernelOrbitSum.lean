import Quasigroup.KernelOrbit

/-! A terminal common kernel gives a proper invariant subspace or
a permuted direct decomposition. Both respect every commuting endomorphism. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Soluble.Linear
open Cross Tensor
universe u v w z
variable {G : Type u} [Group G] {M : Type v} [AddCommGroup M]
    {I : Type w} {H : Subgroup G} {ρ : Rep G M} {N : ℕ}

local notation "End" => AddMonoid.End
variable {D : Subring (End M)} {U V : AddSubgroup M} {f : End M}

variable [Finite M]

structure Invariant (ρ : Rep G M) (U : AddSubgroup M) : Prop where
  positive : U ≠ ⊥
  proper : U ≠ ⊤
  stable : Stable ρ U
  preserved : Preserved ρ U

instance Family.indexed (ρ : Rep G M) (U : AddSubgroup M) :
    Fintype (Family ρ U) := Fintype.ofFinite _

abbrev assemble (ρ : Rep G M) (U : AddSubgroup M) := total (Family.slot (ρ := ρ) (U := U))

structure OrbitSum (ρ : Rep G M) (U : AddSubgroup M) : Prop where
  positive : U ≠ ⊥
  proper : U ≠ ⊤
  preserves : ∀ i : Family ρ U, Preserved ρ (Family.slot i)
  bijective : Function.Bijective (assemble ρ U)

def Breaks (ρ : Rep G M) :=
  (∃ U, Invariant ρ U) ∨ ∃ U, OrbitSum ρ U

theorem split (a : Atom D U) (comm : Commutative D) (ok : Normalizes ρ D)
    (all : ∀ f, Intertwines ρ f → Central D f) : Breaks ρ := by
  have good := Family.good a ok
  by_cases h : (assemble ρ U).range = ⊤
  · exact Or.inr ⟨U,a.pos,a.strict,Family.block a ok all,
      total_injective comm good Subtype.val_injective,fun x =>
        (show x ∈ (assemble ρ U).range by rw [h]; trivial)⟩
  exact Or.inl ⟨_,positive good,h,Family.stable,Family.preserved a ok all⟩

theorem of_kernel (f : End M) (mem : f ∈ D) (nonzero : f ≠ 0)
    (x : M) (ne : x ≠ 0) (kills : f x = 0)
    (comm : Commutative D) (ok : Normalizes ρ D)
    (all : ∀ f, Intertwines ρ f → Central D f) : Breaks ρ := by
  have pos : f.ker ≠ ⊥ := fun z => ne (AddSubgroup.mem_bot.mp (z ▸
    (show x ∈ f.ker from kills)))
  have proper : f.ker ≠ ⊤ := fun z => nonzero (AddMonoidHom.ext fun v =>
    (show v ∈ f.ker by rw [z]; trivial))
  obtain ⟨V,_,atom⟩ := exists_atom (Closed.kernel mem) pos proper
  exact split atom comm ok all

end QIso.Soluble.Linear
