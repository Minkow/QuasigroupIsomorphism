import Quasigroup.DiagonalActionSigns

/-! In the determinant kernel, a stabilizer implication on every coordinate gives a stabilizer implication on the product. -/
noncomputable section
set_option autoImplicit false
open scoped Classical Matrix
namespace QIso.DiagonalAction
open Matrix Carry Wiring Wiring.Copies Finset
universe u v w t z
variable (B : Axis.{u}) {I : Type v} (A : I → Axis.{u}) {X : Type w}
  {d T W a n m : ℕ} {η ζ : ℝ}

abbrev Delta := (i : I) → (ZMod (A i).p)ˣ

def determinant : Changes A →* Delta A where
  toFun g i := det (A i) (g i)
  map_one' := funext fun i => map_one (det (A i))
  map_mul' _ _ := funext fun i => map_mul (det (A i)) _ _

def enter (i : I) : AddAut (A i).V →* Changes A :=
  MonoidHom.mulSingle (fun j => AddAut (A j).V) i

def single (i : I) : Special (A i) →* Changes A :=
  (enter A i).comp (special (A i))

theorem single_det (i : I) (g : Special (A i)) : determinant A (single A i g) = 1 := by
  funext j
  change det (A j) ((Pi.mulSingle i (special (A i) g) : Changes A) j) = 1
  by_cases h : j = i
  · subst j
    rw [Pi.mulSingle_eq_same,special_det]
  rw [Pi.mulSingle_eq_of_ne h,map_one]

theorem combine [Fintype I] (H : Subgroup (Changes A)) (g : Changes A)
    (hg : determinant A g = 1)
    (each : ∀ i x, special (A i) x = g i → single A i x ∈ H) : g ∈ H := by
  apply Subgroup.pi_mem_of_mulSingle_mem (H := H)
  intro i
  obtain ⟨x,e⟩ := lift (A i) (g := g i) (congrFun hg i)
  rw [← e]
  exact each i x e

def onPoints (a : ℕ) : MulAction (Changes A) (Points A a) where
  smul g y := act (slots A a) (copy A a g) y
  one_smul y := by
    change act _ (copy A a 1) y = y
    rw [map_one]
    rfl
  mul_smul g h y := by
    change act _ (copy A a (g*h)) y = _
    rw [map_mul]
    rfl

end QIso.DiagonalAction

