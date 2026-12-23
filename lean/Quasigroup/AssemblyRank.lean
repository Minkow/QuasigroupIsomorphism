import Quasigroup.AssemblySpan

/-! Every nonzero linear combination in the subgroup has a surviving block. This also applies to skew differences in characteristic two. -/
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
variable {g T r : ℕ}

def StrongBlocks (g : ℕ) :=
  ∀ i j, Strong (ZMod (p i)) (B i j) ((p i)^g - 1)

omit [Fintype I] [DecidableEq I] [∀ i, Module (ZMod (p i)) (V i)] in
theorem block_size (q : StrongBlocks p B g) (i j : I) (c : Fin (n i j) → ZMod (p i))
    (h : c ≠ 0) : 2^g ≤ volume (combo (ZMod (p i)) (B i j) c) := by
  have a := q i j c h
  have k : 2^g ≤ (p i)^g := Nat.pow_le_pow_left (Fact.out : (p i).Prime).two_le _
  omega

theorem high [Fintype A] [∀ i, Fintype (V i)]
    (h : Spans e p M B) (q : StrongBlocks p B g)
    (F : Form A) (m : F ∈ group e p M) (z : F ≠ 0) : 2^g ≤ volume F := by
  obtain ⟨c,w⟩ := complete e p M B h F m
  by_contra! u
  apply z
  apply Assembly.ext e p
  intro i j
  have k : c i j = 0 := by
    by_contra a
    have r := block_size p B q i j (c i j) a
    rw [← w i j] at r
    exact (r.trans (subvolume e p i j F)).not_gt u
  rw [w i j,k,map_zero,map_zero]

end QIso.Assembly

