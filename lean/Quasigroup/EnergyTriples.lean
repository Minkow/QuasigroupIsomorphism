import Quasigroup.EnergyEvent
import Mathlib.Combinatorics.Additive.Energy

/-! Inject triples from a partial graph into the additive-energy quadruples. Three translated corners are jointly uniform even when coordinates repeat. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Energy
open Finset Fourier
universe u v w t
variable {A : Type u} [AddCommGroup A] [Fintype A] {B : Type v} [AddCommGroup B]
  {I : Type w} [Fintype I] [DecidableEq I]

variable (f : A → B) (P : A → Prop)
def graph := (univ.filter P).image (fun x => (x,f x))

def para (t : A × A × A) :=
  let u := t.1
  let v := t.2.1
  let w := t.2.2
  P u ∧ P v ∧ P w ∧ P (v+w-u) ∧ f u + f (v+w-u) = f v + f w

omit [AddCommGroup A] [AddCommGroup B] in
theorem on_graph {x : A} (h : P x) : (x,f x) ∈ graph f P :=
  mem_image.mpr ⟨x,mem_filter.mpr ⟨mem_univ x,h⟩,rfl⟩

theorem inject :
    (univ.filter (para f P)).card ≤ addEnergy (graph f P) (graph f P) := by
  let g (x : A) := (x,f x)
  let T (t : A × A × A) :=
    ((g t.1,g t.2.1),(g (t.2.1+t.2.2-t.1),g t.2.2))
  apply card_le_card_of_injOn T
  · rintro ⟨u,v,w⟩ h
    obtain ⟨a,b,c,d,e⟩ := (mem_filter.mp h).2
    refine mem_filter.mpr ⟨mem_product.mpr
      ⟨mem_product.mpr ⟨on_graph f P a,on_graph f P b⟩,
       mem_product.mpr ⟨on_graph f P d,on_graph f P c⟩⟩,?_⟩
    exact Prod.ext (show u+(v+w-u) = v+w by abel) e
  · rintro ⟨u,v,w⟩ _ ⟨x,y,z⟩ _ e
    exact Prod.ext (congrArg (fun q => q.1.1.1) e)
      (Prod.ext (congrArg (fun q => q.1.2.1) e) (congrArg (fun q => q.2.2.1) e))

theorem direct : density (para f P) * (Fintype.card A:ℝ)^3 ≤ addEnergy (graph f P) (graph f P) := by
  rw [density_card,Fintype.card_prod,Fintype.card_prod,← mul_assoc,← pow_two,← pow_succ,
    Nat.cast_pow,div_mul_cancel₀ _ (by exact pow_ne_zero _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))]
  exact Nat.cast_le.mpr (inject f P)

theorem corners (H : A × A × A → ℝ) :
    mean (fun x => mean (fun x' => mean (fun y => mean (fun y' =>
      H (x+y,x'+y,x+y'))))) = mean H := by
  rw [mean_prod H]
  apply Eq.trans _ (mean_const (A := A) _)
  refine mean_congr fun x => ?_
  rw [mean_comm (fun x' y => mean fun y' => H (x+y,x'+y,x+y'))]
  refine mean_equiv (Equiv.addLeft x) _ _ fun y => ?_
  rw [mean_prod]
  refine mean_equiv (Equiv.addRight y) _ _ fun x' => ?_
  exact mean_equiv (Equiv.addLeft x) _ _ fun y' => rfl

end QIso.Energy

