import Supplement.LinearModel.Map
import Supplement.Normalizer.Implementers

/-!
# Nonvanishing and the kernel of the intertwiner

A vector in the kernel of an additive equivariant map brings with
it each of its nonzero coordinates, with arbitrary rescaling. This
uses no compatibility of the intertwiner with either scalar field.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.LinearModel
open _root_.Matrix (SpecialLinearGroup)
open Subgroup BlockTest Steinberg Commuting
universe u v w
variable {K : Type u} [Field K] {N : Type} [Fintype N] [DecidableEq N]
  {V : Type v} [AddCommGroup V] {G : Type w} [Group G] {i j k l : N}
variable {R : SpecialLinearGroup N K →* Ops V}
attribute [local instance] BlockTest.Standard.naturalAction
variable {D : Type u} [Field D] [Module D V] {ρ : G →* AddAut V}
  {π : SpecialLinearGroup N K →* G}

theorem proper [Nontrivial G] (faith : Function.Injective ρ) (onto : Function.Surjective π) :
    (op (ρ.comp π)).ker ≠ ⊤ := by
  intro e
  obtain ⟨g,n⟩ := exists_ne (1 : G)
  obtain ⟨t,rfl⟩ := onto g
  have q := MonoidHom.mem_ker.mp ((Subgroup.eq_top_iff' _).mp e t)
  apply n
  apply faith
  rw [map_one]
  apply AddEquiv.ext
  intro x
  exact DFunLike.congr_fun q x

theorem no_fixed [Nontrivial G] (faith : Function.Injective ρ) (d : Dense ρ D)
    {v : V} (nz : v ≠ 0) (stable : ∀ g, ρ g v = v) : False := by
  let H : AddSubgroup V := {
    carrier := {w | ∀ g, ρ g w = w}
    zero_mem' := fun _ => map_zero _
    add_mem' := by intro a b t s g; rw [map_add,t g,s g]
    neg_mem' := by intro a t g; rw [map_neg,t g] }
  have st (g : G) (a : V) (m : a ∈ H) : ρ g a ∈ H := by
    rw [show ρ g a = a from m g]
    exact m
  have all : ∀ a g, ρ g a = a := d.spans H st stable nz
  obtain ⟨g,n⟩ := exists_ne (1 : G)
  exact n (faith (by rw [map_one]; exact AddEquiv.ext (fun a => all a g)))

theorem pack_nonzero [Nontrivial G] (faith : Function.Injective ρ) (d : Dense ρ D)
    (onto : Function.Surjective π) (z : ParallelZero (op (ρ.comp π)))
    {v : V} (nz : v ≠ 0) (x : Column (op (ρ.comp π)) i v) (ji : j ≠ i) :
    ∃ w, Column.pack z v ji w ≠ 0 := by
  by_contra! h
  apply no_fixed faith d nz
  intro g
  obtain ⟨t,rfl⟩ := onto g
  have act (r s : N) (rs : r ≠ s) (a : K) : dx (op (ρ.comp π)) rs a v = 0 := by
    by_cases e : s = i
    · subst s
      rw [←Column.outside ji rs,←Column.single z,h]
    exact x rs e a
  have f := extend (op (ρ.comp π)) (fun _ => v)
    (fun r s rs a _ => (sub_eq_zero.mp (act r s rs a)).symm)
  exact (f t 0).symm

theorem injection (h : 5 ≤ Fintype.card N) {F : (N → K) →+ V}
    (t : ∀ g w, F (g • w) = R g (F w)) (nz : ∃ w, F w ≠ 0) : Function.Injective F := by
  have step {i j : N} (ij : i ≠ j) (a : K) (w : N → K) (hw : F w = 0) :
      F (Pi.single i (a*w j)) = 0 := by
    have e := t (move K ij a) w
    rwa [Special.action,map_add,hw,zero_add,map_zero] at e
  apply (injective_iff_map_eq_zero _).mpr
  intro v hv
  by_contra b
  obtain ⟨j,n⟩ := Function.ne_iff.mp b
  change v j ≠ 0 at n
  have off (i : N) (ij : i ≠ j) (a : K) : F (Pi.single i a) = 0 := by
    simpa only [div_mul_cancel₀ _ n] using step ij (a/v j) v hv
  have all (i : N) (a : K) : F (Pi.single i a) = 0 := by
    obtain ⟨k,ki,kj,_,_⟩ := Coefficient.pick4 h i j i j
    simpa only [Pi.single_eq_same,mul_one] using step ki.symm a _ (off k kj 1)
  obtain ⟨w,t⟩ := nz
  apply t
  rw [←Finset.univ_sum_single w,map_sum]
  exact Finset.sum_eq_zero (fun i _ => all _ _)

end QIso.Supplement.LinearModel
