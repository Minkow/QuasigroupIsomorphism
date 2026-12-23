import Quasigroup.PanelImages
import Quasigroup.AssemblyAdvance
import Quasigroup.PaletteAlternative

/-! Scan a union of actual blocks from any set of current tables. On success all the blocks have a common short numbering. On failure one component of every true map is constrained. -/
noncomputable section
open scoped Classical
set_option autoImplicit false
namespace QIso.Panel
open Finset Numbering Numbering.Paper Assembly
universe u v w i s t j
variable {I : Type v} {V : I → Type w} [∀ i, AddCommGroup (V i)]
  (p : I → ℕ) [∀ i, Fact (Nat.Prime (p i))]
  (S : Finset (Token (V := V) p)) {r T d : ℕ} {η : ℝ}
  [∀ i, Fintype (V i)]
  {W : I → Type t} [∀ i, AddCommGroup (W i)] [∀ i, Fintype (W i)]
  {Z : Type s} (H : Finset Z) (D : Z → Finset (Token (V := W) p))
  (h : Fits T d r η) (cap : H.card ≤ 2^prefixBits T)
  (small : S.card ≤ 2^matrixBits T)
  (primes : ∀ i, p i ≤ 2^T) (inputs : ∀ j, Fintype.card (W j) ≤ 2^d)

def Complete (S : Finset (Token (V := V) p)) (r d : ℕ) :=
  ∃ (n : I → I → ℕ) (B : ∀ i j, Fin (n i j) → Assembly.Matrix (V := V) p i j),
    Assembly.Ready p S r (rankCut d) B

def projected (i : I) (y : (V i →+ ZMod (p i)) ≃+ (W i →+ ZMod (p i))) :=
  ∃ z ∈ H, ∃ b : ∀ i, V i ≃+ W i, D z = S.image (switch p b) ∧ y = out p b i

omit [∀ i, Fintype (V i)] [∀ i, Fintype (W i)] in
theorem correspond (i j : I) (y : (V i →+ ZMod (p i)) ≃+ (W i →+ ZMod (p i)))
    (u : projected p S H D i y) :
    maps H (bin p S i j).toList (fun z => bin p (D z) i j) y := by
  obtain ⟨z,q,b,v,rfl⟩ := u
  refine ⟨z,q,b j,fun L => ?_⟩
  dsimp only
  rw [mem_toList,v]
  exact bin_move p b S i j L

attribute [local instance] Interpolate.homEq
include h cap small primes inputs in
theorem number :
    (∃ i, Thinning.Images (p i) d η (projected p S H D i)) ∨ Complete p S r d := by
  let F := fun i j => (bin p S i j).toList
  let ks := fun i => Palette.enumeration (ZMod (p i))
  by_cases done : ∀ i j, ∃ n B, scan (ks i) (F i j) r (cutoff (p i) d) = .basis n B
  · choose n B good using done
    refine Or.inr ⟨n,B,fun i j => ?_⟩
    have a := scan_ok (Palette.all (ZMod (p i))) (F i j) r (cutoff (p i) d)
    rw [good] at a
    obtain ⟨v,m,q,s⟩ := a
    exact ⟨v,fun l => mem_toList.mp (m l),q,fun L u => s L (mem_toList.mpr u)⟩
  push Not at done
  obtain ⟨i,j,y⟩ := done
  have size : (F i j).toFinset.card ≤ 2^matrixBits T := by
    simpa [F] using (bin_size p S i j).trans small
  have z := numbered (A := F i j) (p := p i) H (fun u => bin p (D u) i j) h (primes i) cap size (inputs j)
    (Palette.all _) (Palette.all _)
  exact Or.inl ⟨i,Thinning.restrict
    (deliver H _ _ h z.2 y) (correspond p S H D i j)⟩

end QIso.Panel

