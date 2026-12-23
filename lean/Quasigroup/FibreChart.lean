import Quasigroup.FullGroup

/-!
# Entropy drop in a family of translates with local addition (§6)

I and J are labels. There is no ambient group structure on either
label set, and the law on the labels need not be uniform. Within a
fixed pair of input labels the sum is given in group coordinates
up to a translation which may depend on the pair.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Entropy
open Law Prob

structure FibreChart (Ω G I J : Type*) [AddCommGroup G] where
  label : Ω → I
  value : Ω → G
  target : Ω × Ω → J
  total : Ω × Ω → G
  labels : ∀ a b : Ω × Ω, label a.1 = label b.1 → label a.2 = label b.2 →
    target a = target b
  shift : ∀ a b : Ω × Ω, label a.1 = label b.1 → label a.2 = label b.2 →
    total a - total b = plus value value a - plus value value b

namespace FibreChart
variable {Ω G I J : Type*} [AddCommGroup G] (C : FibreChart Ω G I J)

def pairs (a : Ω × Ω) := (C.label a.1,C.label a.2)

theorem within (a b : Ω × Ω) (h : C.pairs a = C.pairs b) :
    C.total a = C.total b ↔ plus C.value C.value a = plus C.value C.value b := by
  rw [← sub_eq_zero, C.shift a b (congrArg Prod.fst h) (congrArg Prod.snd h),sub_eq_zero]

variable [Fintype Ω] (μ : Law Ω)

def score (D : AddSubgroup G) := 2*μ.cond (quotient D C.value) C.label + bits D

def loss (D : AddSubgroup G) :=
  μ.cond (quotient D C.value) C.label + bits D - μ.cond C.value C.label

def drop := (μ.prod μ).cond C.total C.target - μ.cond C.value C.label

theorem replace_sum :
    (μ.prod μ).cond (plus C.value C.value) C.pairs = (μ.prod μ).cond C.total C.pairs := by
  unfold Law.cond joint
  congr 1
  apply Law.change
  intro a b
  simp only [Prod.mk.injEq]
  exact ⟨fun h => ⟨(C.within a b h.2).mpr h.1,h.2⟩,
    fun h => ⟨(C.within a b h.2).mp h.1,h.2⟩⟩

theorem average_drop :
    (μ.prod μ).avg (fun w => (μ.given C.label w.1).dPlus (μ.given C.label w.2)
      (fun a => C.value a.val) (fun b => C.value b.val)) ≤ C.drop μ := by
  rw [μ.conditioned_plus μ C.value C.value C.label C.label]
  have le := (μ.prod μ).cond_decreases C.total (Y := C.pairs) (Z := C.target)
    (fun a b h => C.labels a b (congrArg Prod.fst h) (congrArg Prod.snd h))
  rw [← C.replace_sum μ] at le
  unfold drop pairs at *
  linarith

theorem drop_nonneg : 0 ≤ C.drop μ := by
  apply le_trans _ (C.average_drop μ)
  rw [← (μ.prod μ).avg_const 0]
  exact Law.avg_mono _ fun _ => Law.dPlus_nonneg _ _ _ _

theorem cond_top : μ.cond (quotient (⊤ : AddSubgroup G) C.value) C.label = 0 := by
  unfold Law.cond
  rw [Law.swap, Law.redundant μ (X := C.label) (Y := quotient ⊤ C.value)
    (fun a b _ => (quotient_eq _ _ a b).mpr (AddSubgroup.mem_top _)),sub_self]

theorem score_top : C.score μ ⊤ = bits (⊤ : AddSubgroup G) := by
  simp [score,C.cond_top μ]

theorem loss_top : C.loss μ ⊤ = bits (⊤ : AddSubgroup G) - μ.cond C.value C.label := by
  simp [loss,C.cond_top μ]

variable [Fintype G]

def fibre (a : Ω) : Prob G :=
  ofVar (μ.given C.label a) (fun w => C.value w.val)

theorem gap_bound :
    μ.avg (fun a => μ.avg (fun b => (C.fibre μ a).gap (C.fibre μ b))) ≤ C.drop μ := by
  have h := C.average_drop μ
  rw [avg_prod] at h
  simpa only [fibre,gap_of] using h

theorem average_cost (D : AddSubgroup G) :
    μ.avg (fun a => 2*(C.fibre μ a).distance (flat D)) =
      C.score μ D - μ.cond C.value C.label := by
  unfold fibre score
  simp_rw [dist_eq_objective,objective_eq]
  rw [avg_sub,avg_add,avg_mul,avg_const,cond_avg μ C.value C.label,
    cond_avg μ (quotient D C.value) C.label]
  rfl

theorem loss_nonneg (D : AddSubgroup G) : 0 ≤ C.loss μ D := by
  have h := μ.avg_mono (f := fun _ => 0)
    (g := fun a => (C.fibre μ a).cost D) fun _ => cost_nonneg _ D
  unfold fibre at h
  simp_rw [cost_eq] at h
  rw [avg_const,avg_sub,avg_add,avg_const] at h
  unfold loss
  rw [cond_avg,cond_avg]
  exact h

theorem index_bound (D : AddSubgroup G) (h : C.score μ D ≤ C.score μ ⊤) :
    bits (⊤ : AddSubgroup G) - bits D ≤ 2*C.loss μ ⊤ := by
  rw [C.score_top μ] at h
  rw [C.loss_top μ]
  have he := C.loss_nonneg μ D
  unfold score at h
  unfold loss at he
  linarith

end FibreChart
end QIso.Entropy
