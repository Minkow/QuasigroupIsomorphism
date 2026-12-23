import Quasigroup.WindowSample

/-! Restricting a local space to a subgroup. The refined input and
sum labels recover exactly the two entropy differences in contraction. -/
noncomputable section
set_option autoImplicit false
open Finset
open scoped Classical
namespace QIso.Entropy.Window
open Law Prob
variable {G V Ω : Type*} [AddCommGroup G] [AddCommGroup V] {W : Window G}
    {r s : ℕ}

def logOrder (V : Type*) := Real.logb 2 (Nat.card V)

namespace Space
variable (S : W.Space V r) (A : AddSubgroup V)

def restrict : W.Space A r where
  rep a := S.rep a.val
  short _ := S.short _
  zero := S.zero
  plus a b := S.plus a.val b.val
  unique := fun _ _ h => Subtype.ext (S.unique h)

theorem finer_labels {X : Ω → G} (hx : W.Fits X s) (cap : s+r ≤ W.radius)
    (hr : 2*r ≤ W.radius) (a b : Ω) :
    (S.restrict A).label (X a) = (S.restrict A).label (X b) ↔
      FibreChart.fine A (S.label ∘ X) (S.coord X) a =
        FibreChart.fine A (S.label ∘ X) (S.coord X) b := by
  have h₁ := hx a
  have h₂ := hx b
  rw [(S.restrict A).same_iff (by omega) (by omega) hr]
  simp only [FibreChart.fine,Prod.mk.injEq,quotient_eq,Function.comp_apply]
  constructor
  · rintro ⟨i,hi⟩
    have h : S.Match (X a) (X b) i.val := hi
    have he := S.same (by omega) (by omega) hr h
    have hp := S.unique_match (by omega) (by omega) (S.coord_sub hx cap hr a b he) h
    exact ⟨hp.symm ▸ i.property,he⟩
  · rintro ⟨ha,hb⟩
    exact ⟨⟨_,ha⟩,S.coord_sub hx cap hr a b hb⟩

def atoms (X : Ω → G) : Set V :=
  {v | ∃ a b, W.view (X a-X b) = W.view (S.rep v)}

def Generated (X : Ω → G) := AddSubgroup.closure (S.atoms X) = ⊤

theorem generated {X : Ω → G} (hx : W.Fits X s) (cap : 2*s+r ≤ W.radius)
    (hr : 2*r ≤ W.radius)
    (h : (S.chart hx cap hr).span A = A) : (S.restrict A).Generated X := by
  let K := AddSubgroup.closure ((S.restrict A).atoms X)
  have le : (S.chart hx cap hr).span A ≤ K.map A.subtype := by
    apply (AddSubgroup.closure_le _).mpr
    rintro g ⟨a,b,e,he,hg⟩
    have hc := S.coord_sub hx (by omega) hr a b e
    change S.coord X a - S.coord X b = g at he
    rw [he] at hc
    have ha := hx a
    have hb := hx b
    have hv := (S.match_diff (by omega) (by omega) (by omega)).mp hc
    exact ⟨⟨g,hg⟩,AddSubgroup.subset_closure
      (show (⟨g,hg⟩ : A) ∈ (S.restrict A).atoms X from ⟨a,b,hv⟩),rfl⟩
  rw [h] at le
  apply top_unique
  intro x _
  exact (AddSubgroup.mem_map_iff_mem A.subtype_injective).mp (le x.property)

variable [Fintype Ω] (μ : Law Ω)

def loss (X : Ω → G) := μ.ent (S.label ∘ X) + logOrder V - μ.ent (W.see X)

def delta (X : Ω → G) :=
  ((μ.prod μ).ent (W.see (Law.plus X X)) - μ.ent (W.see X)) -
  ((μ.prod μ).ent (S.label ∘ (Law.plus X X)) - μ.ent (S.label ∘ X))

theorem fine_entropy {X : Ω → G} (hx : W.Fits X s) (cap : s+r ≤ W.radius)
    (hr : 2*r ≤ W.radius) :
    μ.cond (quotient A (S.coord X)) (S.label ∘ X) =
      μ.ent ((S.restrict A).label ∘ X) - μ.ent (S.label ∘ X) := by
  unfold Law.cond
  exact congrArg (· - _) (μ.change fun a b => (S.finer_labels A hx cap hr a b).symm)

theorem loss_identity {X : Ω → G} (hx : W.Fits X s) (cap : 2*s+r ≤ W.radius)
    (hr : 2*r ≤ W.radius) :
    (S.chart hx cap hr).loss μ A = (S.restrict A).loss μ X := by
  simp only [FibreChart.loss,chart,bits,loss,logOrder]
  rw [S.fine_entropy A μ hx (by omega) hr,S.cond_coord μ hx (by omega) hr]
  ring

theorem delta_identity {X : Ω → G} (hx : W.Fits X s) (cap : 2*s+r ≤ W.radius)
    (hr : 2*r ≤ W.radius) :
    (S.chart hx cap hr).drop μ - (S.chart hx cap hr).projected μ A =
      (S.restrict A).delta μ X := by
  rw [S.drop_identity μ hx cap hr]
  simp only [FibreChart.projected,chart,delta]
  rw [S.fine_entropy A _ (pair_short hx) (by omega) hr,
    S.fine_entropy A _ hx (by omega) hr]
  ring

theorem delta_nonneg {X : Ω → G} (hx : W.Fits X s) (cap : 2*s+r ≤ W.radius)
    (hr : 2*r ≤ W.radius) : 0 ≤ S.delta μ X := by
  rw [delta,← S.drop_identity μ hx cap hr]
  exact FibreChart.drop_nonneg _ _

theorem loss_nonneg [Fintype V] {X : Ω → G} (hx : W.Fits X s)
    (cap : 2*s+r ≤ W.radius) (hr : 2*r ≤ W.radius) :
    0 ≤ S.loss μ X := by
  have h := (S.chart hx cap hr).loss_nonneg μ ⊤
  rw [FibreChart.loss_top] at h
  simp only [chart,bits,AddSubgroup.card_top] at h
  rw [S.cond_coord μ hx (by omega) hr] at h
  unfold loss logOrder
  linarith

end Space
end QIso.Entropy.Window
