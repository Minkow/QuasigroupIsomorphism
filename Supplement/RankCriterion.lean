import Supplement.AbsoluteAction

/-!
# From matrix-field irreducibility to prime-field irreducibility

A stable additive subgroup need not be a matrix-field subspace.
One matrix unit with every coefficient forces it to contain a line.
The largest matrix-field subspace inside it is then nonzero.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement
open Module
universe v
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
  {T : Subgroup (V ≃ₗ[K] V)}

def Stable (T : Subgroup (V ≃ₗ[K] V)) (H : AddSubgroup V) :=
  ∀ g ∈ T, ∀ x ∈ H, g x ∈ H

def MatrixUnit (T : Subgroup (V ≃ₗ[K] V)) : Prop :=
  ∃ (u : V) (f : Dual K V), u ≠ 0 ∧ Function.Surjective f ∧
    ∀ H : AddSubgroup V, Stable T H → ∀ x ∈ H, ∀ c : K, (c * f x) • u ∈ H

def interior (K : Type v) [Field K] [Module K V] (H : AddSubgroup V) : Submodule K V where
  carrier := {x | ∀ c : K, c • x ∈ H}
  zero_mem' c := by rw [smul_zero]; exact H.zero_mem
  add_mem' {x y} a b c := by rw [smul_add]; exact H.add_mem (a c) (b c)
  smul_mem' r x a c := by rw [smul_smul]; exact a _

theorem MatrixUnit.simple (m : MatrixUnit T)
    (irr : IrreducibleOver K (additive T.subtype)) {H : AddSubgroup V}
    (s : Stable T H) {x : V} (h : x ∈ H) (nz : x ≠ 0) : H = ⊤ := by
  let L := Submodule.span K (H : Set V)
  have ls (g : T) (y : V) (hy : y ∈ L) : g.val y ∈ L := by
    induction hy using Submodule.span_induction with
    | mem z hz => exact Submodule.subset_span (s _ g.property _ hz)
    | zero => rw [map_zero]; exact L.zero_mem
    | add a b _ _ u v => rw [map_add]; exact L.add_mem u v
    | smul c a _ u => rw [map_smul]; exact L.smul_mem _ u
  have whole : L = ⊤ := by
    apply (irr _ ls).resolve_left
    intro e
    have t : x ∈ L := Submodule.subset_span h
    rw [e,Submodule.mem_bot] at t
    exact nz t
  obtain ⟨u,f,n,onto,w⟩ := m
  obtain ⟨y,hy,ne⟩ : ∃ y ∈ H, f y ≠ 0 := by
    by_contra! van
    have sub : L ≤ LinearMap.ker f := Submodule.span_le.mpr fun z hz =>
      LinearMap.mem_ker.mpr (van z hz)
    obtain ⟨z,hz⟩ := onto 1
    exact one_ne_zero (hz.symm.trans (LinearMap.mem_ker.mp (sub (show z ∈ L by rw [whole]; trivial))))
  have entry : u ∈ interior K H := by
    intro c
    simpa only [div_mul_cancel₀ _ ne] using w H s y hy (c/f y)
  have st (g : T) (z : V) (hz : z ∈ interior K H) : g.val z ∈ interior K H := by
    intro c
    rw [←map_smul]
    exact s _ g.property _ (hz c)
  have full : interior K H = ⊤ := by
    apply (irr _ st).resolve_left
    intro b
    rw [b,Submodule.mem_bot] at entry
    exact n entry
  apply top_unique
  intro z _
  have m : z ∈ interior K H := by rw [full]; trivial
  simpa only [one_smul] using m 1

end QIso.Supplement
