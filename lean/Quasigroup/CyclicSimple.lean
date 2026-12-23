import Quasigroup.CyclicPair
import Quasigroup.ProperSearch

/-! For irreducible prime-field modules every nonzero vector generates additively. A nonzero intertwiner is therefore an isomorphism. -/
set_option autoImplicit false
namespace QIso.CyclicScan
open Short
universe u v w
variable {G : Type u} [Group G] {X : Type v} [AddCommGroup X] [DistribMulAction G X]
  {Y : Type w} [AddCommGroup Y] [DistribMulAction G Y]

variable {p : ℕ} [Fact p.Prime] [Module (ZMod p) X] [Module (ZMod p) Y]

def Simple (G : Type u) [Group G] (X : Type v) [AddCommGroup X] [DistribMulAction G X] :=
  ∀ x : X, x ≠ 0 → Spans G x

theorem from_simple (irr : ¬ Reducible G p X) : Simple G X := by
  intro x ne W st hx z
  let U := W.toZModSubmodule p
  have a : U ≠ ⊥ := by
    intro e
    exact ne (show x ∈ (⊥ : Submodule (ZMod p) X) from e ▸ (show x ∈ U from hx))
  have t : U = ⊤ := by_contra fun n => irr ⟨U,st,a,n⟩
  exact show z ∈ U from by rw [t]; trivial

omit [Fact p.Prime] [Module (ZMod p) X] [Module (ZMod p) Y] in
theorem Simple.injective (s : Simple G X) (f : X →+ Y)
    (h : ∀ (g : G) x, f (g • x) = g • f x) (n : f ≠ 0) : Function.Injective f := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x a
  by_contra ne
  have st (g : G) (v : X) (hv : v ∈ f.ker) : g • v ∈ f.ker := by
    rw [AddMonoidHom.mem_ker,h,AddMonoidHom.mem_ker.mp hv,smul_zero]
  exact n (AddMonoidHom.ext fun z => s x ne f.ker st a z)

omit [Fact p.Prime] [Module (ZMod p) X] [Module (ZMod p) Y] in
theorem Simple.surjective (s : Simple G Y) (f : X →+ Y)
    (h : ∀ (g : G) x, f (g • x) = g • f x) (n : f ≠ 0) : Function.Surjective f := by
  obtain ⟨x,hx⟩ : ∃ x, f x ≠ 0 := by
    by_contra! zero
    exact n (AddMonoidHom.ext zero)
  have st (g : G) (v : Y) (hv : v ∈ f.range) : g • v ∈ f.range := by
    obtain ⟨u,rfl⟩ := hv
    exact ⟨g • u,h _ _⟩
  exact fun y => s _ hx f.range st ⟨x,rfl⟩ y

end QIso.CyclicScan
