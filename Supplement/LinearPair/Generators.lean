import Supplement.LinearPair.Isolate
import Supplement.LinearPair.Scaling

/-!
# Two generators for special linear groups in all dimensions

When the generating unit squares to one, every nonzero scalar
is a sign. Otherwise use a diagonal and an elementary matrix
times a signed cycle, and separate the two factors by conjugation.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.SL
open _root_.Matrix (SpecialLinearGroup)
open Subgroup BlockTest
universe v
variable {K T : Type v} [Field K] [Group T] {N : Type} [Fintype N] [DecidableEq N]
  {i j : N} {π : SpecialLinearGroup N K →* T}
open BlockTest.Standard
attribute [local instance] naturalAction
variable {g d s : SpecialLinearGroup N K} {σ : Equiv.Perm N} {c : N → Kˣ}
  {H : Subgroup (SpecialLinearGroup N K)}
open Finset

theorem signs_generate (e : i ≠ j) {a : Kˣ} (gen : ∀ t : Kˣ, t ∈ Submonoid.powers a)
    (sq : (a : K)^2 = 1) (u : move K e 1 ∈ H) : ∀ b : K, move K e b ∈ H := by
  intro b
  by_cases h : b = 0
  · rw [h,LinearPair.zero]; exact H.one_mem
  obtain ⟨n,t⟩ := (Submonoid.mem_powers_iff _ _).mp (gen (Units.mk0 b h))
  have l : (a : K)^n = b := by rw [←Units.val_pow_eq_pow_val,t]; rfl
  have q : b^2 = (1 : K)^2 := by
    rw [←l,←pow_mul,Nat.mul_comm,pow_mul,sq,one_pow,one_pow]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp q with t|t
  · exact t.symm ▸ u
  rw [t,←zero_sub]
  exact subtract e (by rw [LinearPair.zero]; exact H.one_mem) u

theorem pair [Finite K] : ∃ x y : SpecialLinearGroup N K, Subgroup.closure {x,y} = ⊤ := by
  cases subsingleton_or_nontrivial N with
  | inl t =>
    refine ⟨1,1,generated ?_⟩
    exact fun i j e => (e (Subsingleton.elim i j)).elim
  | inr t =>
    obtain ⟨σ,c,_⟩ := Finset.exists_cycleOn (univ : Finset N)
    have b : (↑(univ : Finset N) : Set N).Nontrivial := by
      simpa only [Finset.coe_univ] using (Set.nontrivial_univ (α := N))
    have e (i : N) : i ≠ σ i := (c.apply_ne b (mem_univ i)).symm
    obtain ⟨i⟩ := (inferInstance : Nonempty N)
    obtain ⟨g,f,w⟩ := signed K σ
    obtain ⟨a,gen⟩ := IsCyclic.exists_monoid_generator (α := Kˣ)
    by_cases sq : (a : K)^2 = 1
    · refine ⟨g,move K (e i) 1,finish c e w (subset_closure (by simp)) i ?_⟩
      exact signs_generate (e i) gen sq (subset_closure (by simp))
    obtain ⟨d,_,h⟩ := contains_pair (H := ⊤) (fun _ _ _ _ => trivial) (e i) a.ne_zero
    let y := move K (e i) 1 * g
    let S := Subgroup.closure {d,y}
    have m : d ∈ S := subset_closure (by simp)
    have u : y ∈ S := subset_closure (by simp)
    obtain ⟨x,nz,r⟩ := rotate w e i a.ne_zero sq h m u
    have all := fill (e i) gen h m nz r
    have hg := (S.mul_mem_cancel_left (all 1)).mp (show move K (e i) 1 * g ∈ S from u)
    exact ⟨d,y,finish c e w hg i all⟩

end QIso.Supplement.SL
