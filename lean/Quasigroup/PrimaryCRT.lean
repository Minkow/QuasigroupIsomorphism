import Quasigroup.PrimaryLayers
import Quasigroup.ShiftCRT

/-! Cyclic coefficients with pairwise distinct primes. Each
summand is counted once even if two local flag lengths agree. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Shifts.CRT
open Action CoarseAnswer Short Schreier Glue
universe u v w s t
variable {K : Type t} [Fintype K] (p e : K → ℕ) [∀ k, Fact (p k).Prime]

omit [Fintype K] in
theorem distinct (inj : Function.Injective p) :
    Pairwise fun i j => (p i ^ e i).Coprime (p j ^ e j) :=
  fun i j h => Nat.Coprime.pow _ _
    ((Nat.coprime_primes (Fact.out : (p i).Prime) (Fact.out : (p j).Prime)).mpr (inj.ne h))

local instance positive : NeZero (∏ k, p k ^ e k) :=
  ⟨Finset.prod_ne_zero_iff.mpr fun k _ => pow_ne_zero _
    (Fact.out : (p k).Prime).ne_zero⟩

def generator (k : K) : ℤ →+ ZMod (p k ^ e k) :=
  (Int.castRingHom _).toAddMonoidHom

omit [Fintype K] [∀ k, Fact (p k).Prime] in
theorem onto (k : K) : Function.Surjective (generator p e k) :=
  ZMod.intCast_surjective

omit [Fintype K] [∀ k, Fact (p k).Prime] in
theorem kill (k : K) (x : ZMod (p k ^ e k)) : p k ^ e k • x = 0 := by
  rw [nsmul_eq_mul,ZMod.natCast_self,zero_mul]

theorem all (k : K) : k ∈ (Finset.univ : Finset K).toList := by simp

variable {G : Type u} [Group G] {A : Type v} [AddCommGroup A]
    {I : Type w} {Z : Type s} {P : Action G I A (ZMod (∏ k, p k ^ e k))}
    {b c : Pattern I (ZMod (∏ k, p k ^ e k)) Z} {u : G} {S : List G}
    (inj : Function.Injective p)
    (h : P.CoarseAnswer (read (fun k => p k ^ e k) (distinct p e inj)) b c u S)
    [Finite I]

theorem digits :
    (h.tests (h.plain p e (generator p e) (onto p e) (kill p e))
      Finset.univ.toList all).tests.length = ∑ k, e k :=
  (h.plain_cost p e (generator p e) (onto p e) (kill p e) _ _).trans (Finset.sum_map_toList ..)

variable [Finite A] {a : ℕ} (size : Nat.card A ≤ 2^a)
    {n cap : K → ℕ} {T : K → Set (Fin 3 → groupOf S)}
    (base : ∀ k, Adic.PrimeFlags.{u,w,w} (h.piece k).perm (p k) (T k) (n k) (cap k))
    (valid : ∀ k, ∀ s ∈ T k, Cross.Screen.{u,w} s (p k) a)

include size base valid

theorem price :
    (h.tests (h.refined p e (generator p e) (onto p e) (kill p e) size base valid)
      Finset.univ.toList all).tests.length = ∑ k, e k * n k :=
  (h.refined_cost p e (generator p e) (onto p e) (kill p e) size base valid _ _).trans (Finset.sum_map_toList ..)

theorem correct (member : G → List G → Bool)
    (ok : ∀ g U, member g U = true ↔ g ∈ groupOf U) {N : Subgroup G}
    (d : P.Layer N) (L : List b.Open) (V : List N) [N.Normal]
    (gen : groupOf V = ⊤) (full : ∀ i, i ∈ L) :
    (reply (h.execute (h.tests (h.refined p e (generator p e) (onto p e) (kill p e)
      size base valid) Finset.univ.toList all) member d L (∏ k, p k ^ e k) V)).Correct
      (P.Exact b c) := by
  apply h.refined_correct p e (generator p e) (onto p e) (kill p e) size base valid _ _ member ok d L _ V
    (system _ _) gen full
  rw [Nat.card_eq_fintype_card,ZMod.card]
end QIso.Shifts.CRT
