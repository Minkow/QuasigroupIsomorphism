import Quasigroup.NumberActual

/-! The source point or vector tuple is fixed before ranging over any target prefix. The third alternative supplies the short lists for numbering. -/
set_option autoImplicit false
namespace QIso.Numbering
open Finset Cluster
universe u v w i j s t
namespace Paper
variable {X : Type u} [AddCommGroup X] {Y : Type v} [AddCommGroup Y]
  {U : Type w} [AddCommGroup U] {V : Type t} [AddCommGroup V]
  {p : ℕ} [Fact (Nat.Prime p)] [Module (ZMod p) Y] [Module (ZMod p) V]
  {r n R : ℕ} (a : X ≃+ U) (b : Y ≃+ V) {B : Fin n → X →+ Y}
  {A : List (X →+ Y)} {S : Finset (U →+ V)}
attribute [local instance] Interpolate.homEq
variable [Fintype X] [Fintype U] [DecidableEq Y] [DecidableEq V]
variable {xs : List X} {ks : List (ZMod p)}
variable {I : Type i} (P : Finset I) (D : I → Finset (U →+ V))
variable {d T : ℕ} {η : ℝ}
  (h : Fits T d r η) (m : p ≤ 2^T)
  (z : P.card ≤ 2^prefixBits T) (small : A.toFinset.card ≤ 2^matrixBits T)
  (inputs : Fintype.card U ≤ 2^d)

def Charged (xs : List X) (A : List (X →+ Y)) (T d r : ℕ) (η : ℝ) :
    Reply X Y (ZMod p) → Prop
  | .low _ F c =>
    let Z := shortImages P D A.toFinset.card c (cutoff p d)
    (Z.card:ℝ) < 2^(η*d) ∧
    ∃ x, xs.find? (nonzero (mix F c)) = some x ∧ mix F c x ≠ 0 ∧
      ∀ k ∈ P, ∀ (a : X ≃+ U) (b : Y ≃+ V), Corresponds a b A (D k) → b (mix F c x) ∈ Z
  | .full n F =>
    let Z := longImages P D p A.toFinset.card n
    1 ≤ n ∧ (n:ℝ) ≤ η*d ∧ (Z.card:ℝ) < 2^(2*η*d*n) ∧
    ∃ x, xs.find? (freeAt (ZMod p) F) = some x ∧ LinearIndependent (ZMod p) (evals F x) ∧
      ∀ k ∈ P, ∀ (a : X ≃+ U) (b : Y ≃+ V), Corresponds a b A (D k) → b ∘ evals F x ∈ Z
  | .basis n F =>
    n < r ∧ Function.Injective (combo (ZMod p) F) ∧
    ∀ k ∈ retained P D A.toFinset.card,
      (bases (ZMod p) (cutoff p d) (D k) n).card ≤ (2^matrixBits T)^r ∧
      ∀ (a : X ≃+ U) (b : Y ≃+ V), Corresponds a b A (D k) →
        move a b F ∈ bases (ZMod p) (cutoff p d) (D k) n

include h m z small inputs

theorem together {q : Reply X Y (ZMod p)}
    (full : ∀ x, x ∈ xs) (ok : Correct A r (cutoff p d) q) :
    Charged P D xs A T d r η q := by
  have v := usable h (Fact.out : p.Prime).two_le
  cases q with
  | low n F c =>
    obtain ⟨_,size,mem,ne,t⟩ := ok
    obtain ⟨x,u,g⟩ := witness full ne
    refine ⟨singles P D h m z small size c,x,u,by rw [mix_eq]; exact g,?_⟩
    intro i hi a b e
    rw [mix_eq]
    exact mem_biUnion.mpr ⟨i,kept a b P D hi e,low_goal a b e mem t g⟩
  | full n F =>
    obtain ⟨eq,mem,t⟩ := ok
    subst n
    obtain ⟨x,u,g⟩ := locate t (by rw [ZMod.card]; exact v.2) full
    refine ⟨h.positive,small_length h,independent_lists P D h z small inputs,x,u,g,?_⟩
    intro i hi a b e
    exact mem_biUnion.mpr ⟨i,kept a b P D hi e,long_goal a b e mem g⟩
  | basis n F =>
    obtain ⟨size,mem,t,span⟩ := ok
    exact ⟨size,inject t v.1,fun i hi => ⟨basis_lists P D small size hi,
      fun a b e => basis_goal a b e mem t span⟩⟩

theorem numbered (enough : ∀ k, k ∈ ks) (full : ∀ x, x ∈ xs) :
    let q := scan ks A r (cutoff p d)
    Correct A r (cutoff p d) q ∧ Charged P D xs A T d r η q := by
  have o := scan_ok enough A r (cutoff p d)
  exact ⟨o,together P D h m z small inputs full o⟩

end Paper
end QIso.Numbering

