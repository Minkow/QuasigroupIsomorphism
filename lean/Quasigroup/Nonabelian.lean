import Quasigroup.Diagonal
import Quasigroup.Consistency

/-!
# Solving all coset rows at a fixed base (§7)

One nonempty coset per row is specified by a shift and a subdirect
parameterization. Unmentioned coordinates may be added as free factors.
The resulting solver criterion quantifies over one endpoint at a time.
No pairwise-to-global implication is assumed.
-/
set_option autoImplicit false
noncomputable section
namespace QIso.Diagonal
open Subgroup QIso.Consistency
universe u v w x
variable {G : Type u} [Group G] {V : Type v} [Group V] {W : Type w} [Group W]

theorem equal_kernels [IsSimpleGroup V] [Nontrivial W] (f : G →* V) (g : G →* W)
    (hf : Function.Surjective f) (hg : Function.Surjective g) (le : f.ker ≤ g.ker) :
    f.ker = g.ker := by
  have n : g.ker.Normal := inferInstance
  rcases (n.map f hf).eq_bot_or_eq_top with trivialImage | full
  · exact le_antisymm le ((Subgroup.map_eq_bot_iff _).mp trivialImage)
  · obtain ⟨w, hw⟩ := exists_ne (1 : W)
    obtain ⟨x, rfl⟩ := hg w
    have h : f x ∈ g.ker.map f := by rw [full]; trivial
    obtain ⟨z, hz, eq⟩ := Subgroup.mem_map.mp h
    exact (hw ((forced_value le eq.symm).trans (MonoidHom.mem_ker.mp hz))).elim

/-- An unrelated pair admits all possible values. -/
theorem free_pair [IsSimpleGroup W] (f : G →* V) (g : G →* W)
    (hf : Function.Surjective f) (hg : Function.Surjective g) (ind : ¬f.ker ≤ g.ker)
    (a : V) (b : W) : ∃ t, f t = a ∧ g t = b := by
  obtain ⟨x, rfl⟩ := hf a
  have n : f.ker.Normal := inferInstance
  have full := (n.map g hg).eq_bot_or_eq_top.resolve_left
    (fun h => ind ((Subgroup.map_eq_bot_iff _).mp h))
  have h : (g x)⁻¹ * b ∈ f.ker.map g := by rw [full]; trivial
  obtain ⟨z, hz, eq⟩ := Subgroup.mem_map.mp h
  exact ⟨x*z, by rw [map_mul, MonoidHom.mem_ker.mp hz, mul_one],
    by rw [map_mul, eq, mul_inv_cancel_left]⟩

variable {I : Type u} {J : Type v} {K : I → Type w} [∀ i, Group (K i)]
  [∀ i, IsSimpleGroup (K i)] {H : J → Type x} [∀ t, Group (H t)]

structure Rows (K : I → Type w) [∀ i, Group (K i)] (H : J → Type x)
    [∀ t, Group (H t)] where
  π : ∀ t i, H t →* K i
  onto : ∀ t i, Function.Surjective (π t i)
  nonab : ∀ i, Nonabelian (K i)
  shift : ∀ _ : J, ∀ i, K i

namespace Rows
variable (P : Rows K H)

def rowOK (s : ∀ i, K i) : Prop :=
  ∀ t, ∃ g : H t, ∀ i, P.shift t i * P.π t i g = s i

def initial : Pairs K := fun i j a b =>
  ∀ t, ∃ g : H t, P.shift t i * P.π t i g = a ∧ P.shift t j * P.π t j g = b

theorem row_iff [Fintype I] (s : ∀ i, K i) : P.rowOK s ↔ Satisfies P.initial s := by
  constructor
  · intro h i j t
    obtain ⟨g, hg⟩ := h t
    exact ⟨g, hg i, hg j⟩
  · intro h t
    let x : ∀ i, K i := fun i => (P.shift t i)⁻¹ * s i
    have pairs : ∀ i j, ∃ g, P.π t i g = x i ∧ P.π t j g = x j := by
      intro i j
      obtain ⟨g, hi, hj⟩ := h i j t
      exact ⟨g, (eq_inv_mul_iff_mul_eq).mpr hi, (eq_inv_mul_iff_mul_eq).mpr hj⟩
    obtain ⟨g, hg⟩ := (pairs_exact (P.π t) (P.onto t) P.nonab x).mpr pairs
    exact ⟨g, fun i => (eq_inv_mul_iff_mul_eq).mp (hg i)⟩

/-- There is an edge as soon as one row determines the second coordinate
from the first. Other rows need not impose the same bijection. -/
def network [Nonempty J] : Network P.initial where
  edge i j := ∃ t, (P.π t i).ker ≤ (P.π t j).ker
  symm := by
    rintro i j ⟨t, h⟩
    exact ⟨t, (equal_kernels _ _ (P.onto t i) (P.onto t j) h).ge⟩
  diagonal := by
    intro i a b h
    obtain ⟨_, ha, hb⟩ := h (Classical.arbitrary J)
    exact ha.symm.trans hb
  determined := by
    rintro i j ⟨t, le⟩ a b c h1 h2
    obtain ⟨g, hg, gb⟩ := h1 t
    obtain ⟨h, hh, hc⟩ := h2 t
    have e := forced_value le (mul_left_cancel (hg.trans hh.symm))
    rw [← gb, ← hc, e]
  free := by
    intro i j _ ind a b t
    have sep : ¬(P.π t i).ker ≤ (P.π t j).ker := fun h => ind ⟨t, h⟩
    obtain ⟨g, hi, hj⟩ := free_pair _ _ (P.onto t i) (P.onto t j) sep
      ((P.shift t i)⁻¹ * a) ((P.shift t j)⁻¹ * b)
    exact ⟨g, by rw [hi, mul_inv_cancel_left], by rw [hj, mul_inv_cancel_left]⟩

/-- Complete fixed-base criterion, including termination and recovery
of simultaneous row lifts from the surviving diagonal projections. -/
theorem simultaneous [Fintype I] [Nonempty J] [∀ i, Finite (K i)] :
    ∃ n, stage P.initial (n+1) = stage P.initial n ∧
      ((∃ s, P.rowOK s) ↔ ∀ x, ∃ a, stage P.initial n x x a a) := by
  obtain ⟨n, stable⟩ := stabilizes P.initial
  refine ⟨n, stable, ?_⟩
  simp only [P.row_iff]
  exact P.network.solved n stable

end Rows
end QIso.Diagonal
