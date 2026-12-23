import Quasigroup.ForecastLists

/-! A failed graph test yields one of the actual paid lists. A rank overload is kept separate and does not presuppose correct center construction. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Forecast
open Finset Filter Fourier
open Cluster.Paper Numbering.Paper
universe u v w s t i j
variable {T d r k g u q m l e N : ℕ}
variable {η : ℝ}
open Assembly Energy
variable {A : Type s} [AddCommGroup A] [Fintype A]
  {I : Type v} [Fintype I] [DecidableEq I]
  {V : I → Type w} [∀ i, AddCommGroup (V i)] [∀ i, Fintype (V i)]
  (a : A ≃+ (∀ i, V i)) (p : I → ℕ)
  [∀ i, Fact (Nat.Prime (p i))] [∀ i, Module (ZMod (p i)) (V i)]
variable {n : ℕ} [NeZero n] [Module (ZMod n) A]
  (h : Costs T d η) (modulus : n ≤ 2^T) (size : Fintype.card I ≤ T)
  (arity : ∀ i, Fintype.card (V i) ≤ 2^d)
open Score
variable {C : Type i} [Fintype C] {Z : Type j} (enc : Z ↪ (C → Bool)) (f : A → Z)
  [DecidableEq A] (xs : List A) (ys : ∀ i, List (V i →+ ZMod (p i)))
  {W : ℕ}
variable (primes : ∀ i, p i ≤ 2^T) (w : W ≤ T)
  (fx : ∀ x, x ∈ xs) (fy : ∀ i y, y ∈ ys i)
  (sq : Squarefree n) (c : Fintype.card C ≤ 2^budget d)

def Overfull (n : ℕ) [NeZero n] [Module (ZMod n) A] (T W d : ℕ) :=
  ∃ i, Cluster.Overload (unit _) (signals a p enc f n d i) T W d (p i)

def first : Test I → Prop
  | .vertical | .horizontal _ => True
  | _ => False

def EarlyExit (n : ℕ) [NeZero n] [Module (ZMod n) A] (T d : ℕ) (η : ℝ) :=
  ∃ i t, first t ∧ ValidTest a p enc f xs ys n T d i t ∧
    Tiny (points a p enc f xs ys fx n T d η i t) d η

theorem to_small (hit : EarlyExit a p enc f xs ys fx n T d η) :
    SmallExit a p enc f xs ys fx n T d η := by
  obtain ⟨i,t,_,v⟩ := hit
  exact ⟨i,t,v⟩

include h primes fy in
theorem early (hit : Interrupt a p enc f xs ys n T W d) :
    Overfull a p enc f n T W d ∨ EarlyExit a p enc f xs ys fx n T d η := by
  obtain ⟨i,u|⟨tight,vert,hor,z⟩⟩ := hit
  · exact Or.inl ⟨i,u⟩
  apply Or.inr
  have t := defect_price h (primes i)
  rcases z with j|⟨φ,v,ne⟩
  · exact ⟨i,.vertical,trivial,tight,rank_price h (vert.trans t),j⟩
  let D := horizontal (p i) (signals a p enc f n d i) xs (ys i) T d
  obtain ⟨L,e⟩ := Cluster.actual_errors tight fx (fy i) φ v
  have j : Tiny (additive D) d η := by
    refine ⟨rank_price h ((add_count D).trans (hor.trans t)),L,(additive_iff L).mpr ?_,?_⟩
    · rw [e]; exact v
    intro r
    exact ne (e.symm.trans (congrArg DFunLike.coe r))
  obtain ⟨k,g⟩ := detect a p (additive D) j
  exact ⟨k,.horizontal i,trivial,tight,g⟩

end QIso.Forecast

