import Quasigroup.Distribution
import Mathlib.Analysis.Convex.StdSimplex

/-!
# Existence of the optimizing pair for the projection step

Optimize over two closed faces of a probability simplex. Both faces
are the positive orientation of the input support, so the second
random variable in the paper is the *negative* of the second coordinate.
The realization removes the zero-weight atoms of the optimizer.
-/
noncomputable section
open Finset
open scoped Classical
set_option autoImplicit false
namespace QIso.Entropy.Law
variable {Ω Δ Λ G : Type*} [Fintype Ω] [Fintype Δ] [Fintype Λ] [Fintype G]
    (μ : Law Ω) (ν : Law Δ) (τ : Law Λ)

def face (S : Set G) := stdSimplex ℝ G ∩ {p | ∀ x ∉ S, p x = 0}

theorem compact_face (S : Set G) : IsCompact (face S) := by
  have e : {p : G → ℝ | ∀ x ∉ S, p x = 0} = ⋂ x ∈ Sᶜ, {p | p x = 0} := by
    ext p; simp
  unfold face
  rw [e]
  exact (isCompact_stdSimplex _).inter_right
    (isClosed_biInter fun i _ => isClosed_eq (continuous_apply i) continuous_const)

theorem feasible {X : Ω → G} {S : Set G} (h : ∀ i, X i ∈ S) :
    μ.dist X ∈ face S :=
  ⟨⟨μ.dist_nonneg X, μ.dist_sum X⟩, fun _ ha => μ.dist_zero fun i he => ha (he ▸ h i)⟩

abbrev Occupied (p : G → ℝ) := {x : G // 0 < p x}

theorem occupied_sum {p : G → ℝ} (hp : p ∈ stdSimplex ℝ G) (f : G → ℝ) :
    ∑ x : Occupied p, p x.val * f x.val = ∑ x, p x * f x := by
  rw [← sum_subtype (univ.filter fun x => 0 < p x) (fun _ => by simp) (fun x => p x * f x)]
  apply sum_subset (filter_subset _ _)
  intro x hx h
  have hh : ¬ 0 < p x := fun h' => h (mem_filter.mpr ⟨hx,h'⟩)
  rw [le_antisymm (le_of_not_gt hh) (hp.1 x), zero_mul]

def realize {p : G → ℝ} (hp : p ∈ stdSimplex ℝ G) : Law (Occupied p) where
  p x := p x.val
  pos x := x.property
  total := by simpa [hp.2] using occupied_sum hp (fun _ => 1)

theorem realized {p : G → ℝ} (hp : p ∈ stdSimplex ℝ G) :
    (realize hp).dist Subtype.val = p := by
  funext a
  simpa [dist,avg,realize,mul_ite] using occupied_sum hp (fun x => if a = x then 1 else 0)

theorem occupied_mem {p : G → ℝ} {S : Set G} (h : p ∈ face S) (a : Occupied p) :
    a.val ∈ S := by
  by_contra ha
  exact a.property.ne' (h.2 _ ha)

variable [AddCommGroup G]

def energy (p q : G → ℝ) :=
  shannon (conv (· - ·) p q) - (shannon p + shannon q)/2

theorem energy_eq (X : Ω → G) (Y : Δ → G) :
    energy (μ.dist X) (ν.dist Y) = μ.dR ν X Y := by
  rw [energy,dR,distribution_entropy,distribution_entropy,distribution_entropy]
  rw [← μ.dist_map₂ ν X Y (· - ·)]
  rfl

theorem continuous_energy (G : Type*) [Fintype G] [AddCommGroup G] :
    Continuous (fun w : (G → ℝ) × (G → ℝ) => energy w.1 w.2) := by
  unfold energy
  exact ((continuous_shannon _).comp (continuous_conv (fun x y : G => x-y))).sub
    ((((continuous_shannon _).comp continuous_fst).add
      ((continuous_shannon _).comp continuous_snd)).div_const _)

def objective (r : G → ℝ) (β : ℝ) (w : (G → ℝ) × (G → ℝ)) :=
  energy w.1 w.2 + β * (energy w.1 r + energy w.2 r)

theorem continuous_objective (r : G → ℝ) (β : ℝ) : Continuous (objective r β) := by
  have h := continuous_energy G
  have hr : Continuous (fun x : G → ℝ => energy x r) := by
    have hc : Continuous (fun _ : G → ℝ => r) := continuous_const
    have ht : Continuous (fun x : G → ℝ => (x,r)) := continuous_id.prodMk hc
    have hcomp := h.comp ht
    exact hcomp
  have hf : Continuous (fun w : (G → ℝ) × (G → ℝ) => energy w.1 r) := hr.comp continuous_fst
  have hs : Continuous (fun w : (G → ℝ) × (G → ℝ) => energy w.2 r) := hr.comp continuous_snd
  have hb : Continuous (fun _ : (G → ℝ) × (G → ℝ) => β) := continuous_const
  have hc := h.add (hb.mul (hf.add hs))
  exact hc

def IsBest (X : Ω → G) (Y : Δ → G) (N : Λ → G) (β : ℝ) : Prop :=
  IsMinOn (objective (τ.dist N) β) (face (Set.range N) ×ˢ face (Set.range N))
    (μ.dist X,ν.dist Y)

/-- A minimizer on the closed faces. Its law may discard atoms of the reference law. -/
structure Optimum (τ : Law Λ) (N : Λ → G) (β : ℝ) where
  p : G → ℝ
  q : G → ℝ
  hp : p ∈ face (Set.range N)
  hq : q ∈ face (Set.range N)
  least : IsMinOn (objective (τ.dist N) β) (face (Set.range N) ×ˢ face (Set.range N)) (p,q)

theorem minimum (N : Λ → G) (β : ℝ) : Nonempty (Optimum τ N β) := by
  have h := compact_face (Set.range N)
  have hmem := τ.feasible (fun i => Set.mem_range_self (f := N) i)
  obtain ⟨w, hw, hmin⟩ := (h.prod h).exists_isMinOn
    ⟨(τ.dist N,τ.dist N),hmem,hmem⟩ (continuous_objective (τ.dist N) β).continuousOn
  exact ⟨w.1,w.2,hw.1,hw.2,hmin⟩

theorem Optimum.best {N : Λ → G} {β : ℝ} (P : Optimum τ N β) :
    (realize P.hp.1).IsBest (realize P.hq.1) τ Subtype.val Subtype.val N β := by
  rw [IsBest,realized,realized]
  exact P.least

end QIso.Entropy.Law
