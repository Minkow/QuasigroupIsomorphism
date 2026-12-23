import Quasigroup.SharedExit

/-! One short basis for arbitrarily many matrices. No bound on the length of the source list enters the exit or the count of simultaneous images. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Shared
open Finset
universe u v w i j s t a b c
variable {Ω : Type u} {J : Type v} {A : Type w} {B : Type i} {I : Type j}
  {R : Ω → Prop} {D : J → Ω → Prop} {n m k r : ℕ} {f : Ω → A} {g : Ω → B}
open Numbering Numbering.Paper Cluster
variable {X : Type s} [AddCommGroup X] {Y : Type t} [AddCommGroup Y]
  {U : Type a} [AddCommGroup U] {V : Type b} [AddCommGroup V]
  (a : Ω → X ≃+ U) (b : Ω → Y ≃+ V)
  {p d T : ℕ} {η : ℝ}
  {F : Fin n → X →+ Y} {L : X →+ Y}
variable [Fact p.Prime] [Module (ZMod p) Y] [Module (ZMod p) V]
    [Fintype X] [Fintype U]
    (H : Finset J) (h : Fits T d r η) (cap : H.card ≤ 2^prefixBits T)
    (small : k ≤ matrixBits T)
    (prime : p ≤ 2^T) (inputs : Fintype.card U ≤ 2^d)
    (quiet : ¬ Thinning.Images p d η (action D H b))
attribute [local instance] Interpolate.homEq

include h cap small prime inputs quiet

theorem extract (M : List (X →+ Y)) (y : ∀ L ∈ M, Narrow D k (result a b L)) :
    ∃ (n : ℕ) (B : Fin n → X →+ Y),
      scan (Palette.enumeration (ZMod p)) M r (cutoff p d) = .basis n B ∧
      n < r ∧ (∀ i, B i ∈ M) ∧ Strong (ZMod p) B (cutoff p d) ∧
        ∀ L ∈ M, ∃ v, L = combo (ZMod p) B v := by
  have ok := scan_ok (Palette.all (ZMod p)) M r (cutoff p d)
  cases eq : scan (Palette.enumeration (ZMod p)) M r (cutoff p d) with
  | low n F c =>
    rw [eq] at ok
    obtain ⟨_,v,m,z,l⟩ := ok
    exact (no_low a b H h cap small prime quiet (F := F) (fun i => y _ (m i)) v c z l).elim
  | full n F =>
    rw [eq] at ok
    obtain ⟨v,m,z⟩ := ok
    exact (no_long a b H h cap small inputs quiet (F := F) (fun i => y _ (m i)) v z).elim
  | basis n F =>
    rw [eq] at ok
    exact ⟨n,F,rfl,ok⟩

variable [Fintype Y]

theorem short :
    ∃ (n : ℕ) (B : Fin n → X →+ Y), n < r ∧
      (∀ i, Narrow D k (result a b (B i))) ∧ Strong (ZMod p) B (cutoff p d) ∧
      ∀ L, Narrow D k (result a b L) → ∃ v, L = combo (ZMod p) B v := by
  letI : Finite (X →+ Y) := Finite.of_injective (fun G : X →+ Y => (G : X → Y))
    DFunLike.coe_injective
  let S := {L | Narrow D k (result a b L)}
  let M := (Set.toFinite S).toFinset.toList
  have iffM (L) : L ∈ M ↔ Narrow D k (result a b L) := by simp [M,S]
  obtain ⟨n,B,_,l,m,z,c⟩ := extract a b H h cap small prime inputs quiet M
    (fun L => (iffM L).mp)
  exact ⟨n,B,l,fun i => (iffM _).mp (m i),z,fun L y => c L ((iffM L).mpr y)⟩

theorem code (j : J) : Code (D j) (k*r) (Sync D k a b) := by
  obtain ⟨n,B,l,m,_,z⟩ := short a b H h cap small prime inputs quiet
  have y := lifts a b m j
  rw [← pow_mul] at y
  refine (encode (y.weaken (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ l.le)))
      (P := Sync D k a b) ?_)
  intro e t _ _ eq L v
  obtain ⟨w,rfl⟩ := z L v
  rw [result,result,combo_move,combo_move,eq]

end QIso.Shared

