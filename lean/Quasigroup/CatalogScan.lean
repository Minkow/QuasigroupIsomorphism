import Quasigroup.CatalogReconstruct

/-! Compile a matrix pool by scanning its finite set of questions. Only the basis outcome initiates enumeration. The other outcomes are impossible under the no-exit hypothesis. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Catalog
open Finset
universe u v w i j a b c s t
variable {Ω : Type u} {J : Type v} {A : Type w} {B : Type i} {I : Type j}
    {D : J → Ω → Prop} {eval : Ω → A → B} {n m k r : ℕ}
open Numbering Numbering.Paper Cluster
open Shared (result)
variable {X : Type s} [AddCommGroup X] {Y : Type t} [AddCommGroup Y]
  {U : Type a} [AddCommGroup U] {V : Type b} [AddCommGroup V]
  (a : Ω → X ≃+ U) (b : Ω → Y ≃+ V)
  {p d T : ℕ} {η : ℝ}
  {F : Fin n → X →+ Y} {L : X →+ Y}
variable [Fact p.Prime] [Module (ZMod p) Y] [Module (ZMod p) V]
  (P : Pool J (X →+ Y) (U →+ V)) (j : J)
variable [Fintype X] [Fintype U]
  (H : Finset J) (h : Fits T d r η) (cap : H.card ≤ 2^prefixBits T)
  (small : k ≤ matrixBits T)
  (prime : p ≤ 2^T) (inputs : Fintype.card U ≤ 2^d)
  (quiet : ¬ Thinning.Images p d η (Shared.action D H b))

def guesses (p : ℕ) [Fact p.Prime] [Module (ZMod p) Y] [Module (ZMod p) V]
    (r d : ℕ) : Trials.{max a b} ((X →+ Y) → (U →+ V)) :=
  match scan (Palette.enumeration (ZMod p)) P.asks.toList r (cutoff p d) with
  | .basis _ B => (Trials.trials (tuples P j B)).change (recombine p B)
  | _ => Trials.skip _

include h cap small prime inputs quiet in
theorem scan_sound (v : Good D (fun e L => act (a e) (b e) L) k P) :
    Runs (D j) (k*r) (guesses P j p r d) (fun e x => Agrees P x (act (a e) (b e))) := by
  obtain ⟨n,B,eq,l,u,_,span⟩ := Shared.extract a b H h cap small prime inputs quiet
    P.asks.toList (fun _ m => v.narrow (mem_toList.mp m))
  simp only [guesses,eq]
  exact (reconstruct a b P j v (F := B) (p := p) (fun i => mem_toList.mp (u i))
    (fun L m => span L (mem_toList.mpr m))).weaken (Nat.mul_le_mul_left k l.le)

include h cap small prime inputs quiet in
theorem local_block (P : Pool J A B) (x : A → (X →+ Y)) (y : B → (U →+ V))
    (v : Good D eval k P)
    (z : ∀ e L, y (eval e L) = act (a e) (b e) (x L)) :
    Runs (D j) (k*r) (guesses (projectList P x y) j p r d)
      (fun e f => ∀ L ∈ P.asks, f (x L) = y (eval e L)) := by
  have u := scan_sound a b _ j H h cap small prime inputs quiet (projected P x y v z)
  refine ⟨u.1,fun e m => ?_⟩
  obtain ⟨i,c⟩ := u.2 e m
  exact ⟨i,fun L l => (c _ (mem_image_of_mem x l)).trans (z e L).symm⟩

end QIso.Catalog

