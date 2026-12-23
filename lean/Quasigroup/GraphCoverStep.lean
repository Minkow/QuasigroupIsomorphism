import Quasigroup.GraphCoverGuard
import Quasigroup.GraphCoverScale

/-! A single trimmed calculation gives centers, the checked short-fiber hypotheses, and a strict bound for the remaining prefixes. Keep all the centers to avoid a second choice. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.GraphCover
open Finset Filter Fourier Energy Forecast
open Cluster.Paper Numbering.Paper
universe u v w i j t
variable {T W d p n k a b l r : ℕ} {η ζ : ℝ}
variable {X : Type u} [AddCommGroup X] {Y : Type v} [AddCommGroup Y]
    {U : Type i} [AddCommGroup U] {V : Type j} [AddCommGroup V]
    {J : Type w} (H : Finset J)
variable [Fintype X] [Fintype Y] [Fintype U] [Fintype V]
    [Fact p.Prime] [Module (ZMod p) U] [Module (ZMod p) V]
    (A : X → Finset U) (B : J → Y → Finset V)
    (h : Costs T d η) (cap : H.card ≤ 2^prefixBits T)
    (w : W ≤ T) (inv : 1 ≤ η*W)
variable {R : U ≃+ V → Prop} (quiet : ¬Concentration.Exit p d η ζ R)
    (matched : ∀ e, R e → accepts H A B e)

def list (p W T d : ℕ) := graphs (Sparse.trimmed A (cut W T)) p T d

structure Step (p W T d : ℕ) [Fact p.Prime] [Module (ZMod p) U] (η : ℝ) : Prop where
  split : Sparse.Dichotomy A (cut W T)
  small : (list A p W T d).card ≤ capacity T
  rank : tight (Sparse.trimmed A (cut W T)) p T d
  clear : GraphCover.clear (Sparse.trimmed A (cut W T)) p T d
  pass : ∃ S : Energy.Scale (X × U), Sparse.Conditions (K := ZMod p) (I := Fin (side d))
    S (Sparse.trimmed A (cut W T)) (list A p W T d) (tau d η) (rho d)
  left : density (Sparse.pending A (list A p W T d)) <
    cut W T * density (Sparse.raw A) + rho d

omit [Module (ZMod p) V] in
theorem Step.pair (j : J) (s : Step A p W T d η) (E : X ≃+ Y) (e : U ≃+ V)
    (rel : ∀ x y, y ∈ A x ↔ e y ∈ B j (E x)) :
    Cluster.Paired E e (list A p W T d) (list (B j) p W T d) :=
  paired _ _ E e (trim A _ E e rel _) s.rank s.clear

include cap quiet matched in
theorem step (ρ : Panel.Room d) (q : Panel.Range W T d η ζ)
    (size : Fintype.card Y ≤ 2^(d*T)) (small : Fintype.card U ≤ 2^d)
    (other : Fintype.card V ≤ 2^d)
    (large : (2:ℝ)^(20*η*d) ≤ Fintype.card U) (prime : p ≤ 2^W)
    (safe : NoForms H A B d η) (sq : Squarefree n) (base : n ≤ 2^T)
    (killed : ∀ x : X × U, n • x = 0) (full : Fintype.card (X × U) ≤ 2^(d*T)) :
    Step A p W T d η := by
  have h := q.costs ρ
  have split := alternatives H A B ρ q size small other large prime matched quiet cap
  let L : ℝ := cut W T
  let D := Sparse.trimmed A L
  let G := fun j => Sparse.trimmed (B j) L
  have m := trimmed H A B matched L
  have a : NoForms H D G d η := by
    intro S N t
    exact safe S N (fun j v E e r => t j v E e (trim _ _ E e r L))
  have y := prime.trans (Nat.pow_le_pow_right (by decide) q.width)
  have thin' : ∀ x, (D x).card ≤ 2^densityBits d := thin A _ _ (cut_le h q.width)
  let F := scale h sq base killed full
  obtain ⟨b,c,v,z⟩ := regular H D G h cap q.width q.inverse quiet m (S := F)
    a y thin' sq le_rfl le_rfl size
  refine ⟨split,c.le.trans (GraphCover.cap y),b,v,⟨_,z⟩,?_⟩
  rcases Sparse.next_step A (list A p W T d) (tau d η) F L
    (zero_le_one.trans (positive W T)) split z with ⟨u,t⟩ | done
  · let N := fun j => Sparse.values (G j) (graphs (G j) p T d) (tau d η)
    exfalso
    apply no_points H D G h cap quiet m _ N (fun j _ E e rel =>
      Cluster.frequent_change E e rel _ (paired _ _ E e rel b v))
    exact ⟨u.trans (offset_price h (c.le.trans (center_price h y)) (cut_le h q.width)),t⟩
  exact done

end QIso.GraphCover

