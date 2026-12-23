import Quasigroup.SharedBasis

/-! Read an ordinary block or a polar block of a quadratic coordinate using the same ordered pair of positions. All other prime-valued functionals are zero. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Shared
open Finset
universe u v w i j s t a b c
variable {Ω : Type u} {J : Type v} {A : Type w} {B : Type i} {I : Type j}
  {R : Ω → Prop} {D : J → Ω → Prop} {n m k r : ℕ} {f : Ω → A} {g : Ω → B}
open Plot Palette Numbering.Paper
open scoped Forecast
variable {p d T W : ℕ} {η ζ : ℝ} {V : Type t} [AddCommGroup V]
  (M N : Panel.Slot.{s,u} Ω)

def dual (q : ℕ) (e : Ω) := Thinning.dualMap q (N.action e)

def Pair (D : J → Ω → Prop) (k : ℕ) (M N : Panel.Slot.{s,u} Ω) (e t : Ω) :=
  Sync D k M.action N.action e t ∧
    ∀ q : ℕ, q.Prime → Sync D k M.action (dual N q) e t

theorem other [Fact p.Prime] [Module (ZMod p) V] {q : ℕ} (b : q.Prime) (c : q ≠ p)
    (f : V →+ ZMod q) (x : V) : f x = 0 := by
  letI := Fact.mk b
  have h : (p : ZMod q) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff,Nat.prime_dvd_prime_iff_eq b (Fact.out : p.Prime)]
    exact c
  apply (mul_eq_zero.mp (show (p : ZMod q)*f x = 0 from ?_)).resolve_left h
  rw [← nsmul_eq_mul,← map_nsmul,← Nat.cast_smul_eq_nsmul (ZMod p),ZMod.natCast_self,
    zero_smul,map_zero]

theorem combine_dual [Fact p.Prime] [Module (ZMod p) N.dst.V] {e t : Ω}
    (u : Sync D k M.action N.action e t)
    (v : Sync D k M.action (dual N p) e t) : Pair D k M N e t := by
  refine ⟨u,fun q h => ?_⟩
  by_cases c : q = p
  · rwa [c]
  intro L _
  ext x y
  rw [other (p := p) h c,other (p := p) h c]

theorem pair_code (H : Finset J) (h : Fits T d r η) (cap : H.card ≤ 2^prefixBits T)
    (small : k ≤ matrixBits T) (prime : W ≤ T)
    (inputs : Fintype.card M.dst.V ≤ 2^d)
    (v : Restriction.Supported W d n η ζ (active D H) N) (j : J) :
    Code (D j) (k*r+k*r) (Pair D k M N) := by
  obtain ⟨p,hp,A,B,y,_,_,quiet⟩ := v
  have pr := y.trans (Nat.pow_le_pow_right (by decide) prime)
  have c := code M.action N.action H h cap small pr inputs
    (D := D) (fun a => quiet (Or.inl (Or.inl a))) j
  have z : ¬ Thinning.Images p d η (action D H (dual N p)) := by
    intro b
    apply quiet
    refine Or.inl (Or.inr (Thinning.restrict b ?_))
    rintro _ ⟨_,⟨e,i,rfl⟩,rfl⟩
    exact ⟨e,i,rfl⟩
  have l := code M.action (dual N p) H h cap small pr inputs z j
  exact (c.both l).imp fun _ _ _ _ a => combine_dual M N a.1 a.2

end QIso.Shared

