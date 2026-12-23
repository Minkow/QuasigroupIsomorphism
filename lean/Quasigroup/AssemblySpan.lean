import Quasigroup.AssemblyEntry
import Quasigroup.AssemblyTranspose

/-! Extend the coefficient cover of a generator list to the entire generated subgroup. An array of coefficients always labels at most one whole form. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Assembly
open Finset Fourier Shifts
universe u v w s t i j
variable {A : Type u} [AddCommGroup A] {I : Type v} [Fintype I] [DecidableEq I]
  {V : I → Type w} [∀ i, AddCommGroup (V i)]
  (e : A ≃+ (∀ i, V i))
variable (p : I → ℕ) [∀ i, Fact (Nat.Prime (p i))] [∀ i, Module (ZMod (p i)) (V i)]
variable (M : ∀ i, Finset (A →+ (V i →+ ZMod (p i))))
open Cluster Predictor
variable {n : I → I → ℕ}
  (B : ∀ i j, Fin (n i j) → V j →+ (V i →+ ZMod (p i)))

abbrev Code (p : I → ℕ) (n : I → I → ℕ) := ∀ i j, Fin (n i j) → ZMod (p i)

def Names (F : Form A) (c : Code p n) :=
  ∀ i j, entry e p i j F = combo (ZMod (p i)) (B i j) (c i j)

def Spans :=
  ∀ F ∈ seeds e p M, ∀ i j, ∃ c, entry e p i j F = combo (ZMod (p i)) (B i j) c

theorem complete (h : Spans e p M B) (F : Form A) (hF : F ∈ group e p M) :
    ∃ c, Names e p B F c := by
  have t (i j : I) : group e p M ≤
      (LinearMap.range (combo (ZMod (p i)) (B i j))).toAddSubgroup.comap (entry e p i j) := by
    apply (AddSubgroup.closure_le _).mpr
    intro G g
    obtain ⟨v,hv⟩ := h G g i j
    exact LinearMap.mem_range.mpr ⟨v,hv.symm⟩
  have w (i j : I) : ∃ c, entry e p i j F = combo (ZMod (p i)) (B i j) c := by
    obtain ⟨c,k⟩ := LinearMap.mem_range.mp (t i j hF)
    exact ⟨c,k.symm⟩
  choose c hc using w
  exact ⟨c,hc⟩

theorem recovered {F G : Form A} {c : Code p n}
    (a : Names e p B F c) (b : Names e p B G c) : F = G :=
  Assembly.ext e p fun i j => (a i j).trans (b i j).symm

theorem size [Fintype A] (h : Spans e p M B) :
    Fintype.card (group e p M) ≤ Fintype.card (Code p n) := by
  choose c hc using fun F : group e p M => complete e p M B h F F.property
  apply Fintype.card_le_of_injective c
  intro F G a
  exact Subtype.ext (recovered e p B (a ▸ hc F : Names e p B F (c G)) (hc G))

end QIso.Assembly

