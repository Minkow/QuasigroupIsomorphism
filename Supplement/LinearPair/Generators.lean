import Supplement.LinearPair.Cycle

/-!
# Two explicit generators for SL in dimension at least five

The first is a signed lift of a long cycle. The second combines a
unit elementary matrix and a diagonal whose first nontrivial entry
generates the multiplicative group. One of the transported roots
meets the diagonal in just this entry.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.LinearPair
open Matrix Subgroup BlockTest Steinberg
open BlockTest.Standard
attribute [local instance] naturalAction
universe u
variable {K : Type u} [Field K] {N : Type} [Fintype N] [DecidableEq N]
  {i j k l : N} {s t : Kˣ} {σ : Equiv.Perm N} {f : N → Kˣ}
  {g : SpecialLinearGroup N K} {H : Subgroup (SpecialLinearGroup N K)}

open Finset

theorem scale (h : 5 ≤ Fintype.card N) (a : Kˣ) (gen : ∀ t : Kˣ, t ∈ Submonoid.powers a)
    (ij : i ≠ j) (il : i ≠ l) (jl : j ≠ l) (m : (std K h).torus il a ∈ H)
    (b : K) (nz : b ≠ 0) (x : move K ij b ∈ H) : ∀ c : K, move K ij c ∈ H := by
  intro c
  by_cases z : c = 0
  · rw [z,zero]
    exact H.one_mem
  let t := Units.mk0 (c/b) (div_ne_zero z nz)
  obtain ⟨n,e⟩ := Submonoid.mem_powers_iff _ _ |>.mp (gen t)
  have m' : (std K h).torus il t ∈ H := by
    rw [←e,torus_pow h]
    exact H.pow_mem m n
  have v := advance h ((std K h).torus_weight il t) m' ij x
  simpa only [scalars,ite_true,if_neg ij.symm,if_neg jl,Equiv.refl_apply,Units.val_one,
    div_one,t,Units.val_mk0,div_mul_cancel₀ _ nz] using v

theorem pair [Finite K] (h : 5 ≤ Fintype.card N) :
    ∃ x y : SpecialLinearGroup N K, Subgroup.closure {x,y} = ⊤ := by
  letI := Fintype.ofFinite K
  obtain ⟨σ,c,_⟩ := Finset.exists_cycleOn (univ : Finset N)
  have b : (↑(univ : Finset N) : Set N).Nontrivial :=
    Finset.one_lt_card_iff_nontrivial.mp (by rw [card_univ]; omega)
  have d (i : N) : i ≠ σ i := (c.apply_ne b (mem_univ i)).symm
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card N)
  obtain ⟨k,ki,kj,_,_⟩ := Coefficient.pick4 h i (σ i) i (σ i)
  obtain ⟨l,li,lj,lk,lt⟩ := Coefficient.pick4 h i (σ i) k (σ k)
  obtain ⟨a,gen⟩ := IsCyclic.exists_monoid_generator (α := Kˣ)
  obtain ⟨g,f,w⟩ := lift h K σ
  let y := (std K h).torus lk.symm a * move K (d i) 1
  let S := Subgroup.closure ({g,y} : Set (SpecialLinearGroup N K))
  have mg : g ∈ S := subset_closure (by simp)
  have my : y ∈ S := subset_closure (by simp)
  obtain ⟨m,u⟩ := separate h (d i) lk.symm ki.symm li.symm kj.symm lj.symm a my
  obtain ⟨r,nz,x⟩ := nonzero c d w mg i u k
  exact ⟨g,y,full c d w mg k (scale h a gen (d k) lk.symm lt.symm m r nz x)⟩

end QIso.Supplement.LinearPair
