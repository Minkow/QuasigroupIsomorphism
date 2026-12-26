import Supplement.DeletedModel
import Quasigroup.AltSimple

/-!
# The dimension available to a central cover of an alternating group

An element of the kernel fixing one nonzero vector is trivial. Recording
that vector's image and the permutation therefore costs at most one
power of the size of the module in addition to the factorial.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Alternating
open Module Subgroup Equiv
universe u v w t
variable {G : Type u} [Group G] {I : Type t} [Fintype I]
  {D : Type w} [Field D] {V : Type v} [AddCommGroup V] [Module D V]
  {ρ : G →* AddAut V} {σ : G →* Perm I}

structure Cover (σ : G →* Perm I) : Prop where
  onto : σ.range = alternatingGroup I
  central : σ.ker ≤ center G

theorem kernel_free (h : Cover σ) (faith : Function.Injective ρ) (d : Dense ρ D)
    {g : G} (hg : σ g = 1) {x : V} (nx : x ≠ 0) (fix : ρ g x = x) : g = 1 := by
  let L := (ρ g).toAddMonoidHom.eqLocus (AddMonoidHom.id V)
  have st (a : G) (v : V) (hv : v ∈ L) : ρ a v ∈ L := by
    change ρ g (ρ a v) = ρ a v
    change ρ g v = v at hv
    have t := mem_center_iff.mp (h.central (MonoidHom.mem_ker.mpr hg)) a
    change (ρ g * ρ a) v = ρ a v
    rw [←map_mul,←t,map_mul]
    exact congrArg (ρ a) hv
  apply faith
  rw [map_one]
  exact AddEquiv.ext (fun v => d.spans L st (x := x) fix nx v)

theorem cover_order [Nontrivial V] [Finite V] (h : Cover σ)
    (faith : Function.Injective ρ) (d : Dense ρ D) :
    Nat.card G ≤ (Fintype.card I).factorial * Nat.card V := by
  obtain ⟨x,nx⟩ := exists_ne (0 : V)
  let f (g : G) := (σ g,ρ g x)
  have inj : Function.Injective f := by
    intro g b e
    apply inv_mul_eq_one.mp
    apply kernel_free h faith d _ nx
    · rw [map_mul,map_inv]
      change (ρ g).symm (ρ b x) = x
      rw [←show ρ g x = ρ b x from congrArg Prod.snd e]
      exact (ρ g).symm_apply_apply _
    rw [map_mul,map_inv,show σ g = σ b from congrArg Prod.fst e,inv_mul_cancel]
  have t := Nat.card_le_card_of_injective f inj
  rwa [Nat.card_prod,Nat.card_perm,Nat.card_eq_fintype_card (α := I)] at t

theorem dimensions {m n : ℕ} (lo : 35 < m) (big : 2^(18*m) < n^n) :
    84 ≤ n ∧ ∃ r : ℕ, 7*r+2 ≤ n ∧ m < r.choose 2 := by
  have large : 84 ≤ n := by
    by_contra! hn
    have t : n^n ≤ (2^7)^83 :=
      (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by decide) (by omega))
    have lift (a b c : ℕ) (h : a*b ≤ c) : (2^a)^b ≤ (2:ℕ)^c := by
      rw [←pow_mul]
      exact Nat.pow_le_pow_right (by decide) h
    exact big.not_ge (t.trans (lift 7 83 _ (by omega)))
  let r := (n-2)/7
  have hr : 11 ≤ r := by unfold r; omega
  have hn : n ≤ 8*r := by unfold r; omega
  have grow (a : ℕ) (ha : 11 ≤ a) : 8*a ≤ 2^a := by
    induction a, ha using Nat.le_induction with
    | base => norm_num
    | succ a _ ih => rw [pow_succ]; omega
  refine ⟨large,r,by unfold r; omega,?_⟩
  by_contra! bad
  have bound := (Nat.pow_le_pow_left (hn.trans (grow r hr)) n).trans
    (Nat.pow_le_pow_right (by positivity) hn)
  rw [←pow_mul] at bound
  rw [Nat.choose_two_right] at bad
  apply big.not_ge
  apply bound.trans
  apply Nat.pow_le_pow_right (by decide)
  have t : r*(r-1) = r*r-r := Nat.mul_sub_one r r
  have e : 11*r ≤ r*r := Nat.mul_le_mul_right r hr
  rw [mul_left_comm]
  omega

theorem small_dimension [Nontrivial V] [Finite V] [Finite D] (h : Cover σ)
    (faith : Function.Injective ρ) (d : Dense ρ D)
    (dim : 35 < finrank D V) (order : Nat.card V ^ 19 < Nat.card G) :
    84 ≤ Fintype.card I ∧
      ∃ r : ℕ, 7*r+2 ≤ Fintype.card I ∧ finrank D V < r.choose 2 := by
  letI : FiniteDimensional D V := Module.Finite.of_finite
  apply dimensions dim
  have t := order.trans_le (cover_order h faith d)
  rw [pow_succ] at t
  have l := Nat.lt_of_mul_lt_mul_right t
  rw [Module.natCard_eq_pow_finrank (K := D),←pow_mul,mul_comm (finrank D V)] at l
  exact (Nat.pow_le_pow_left (show 2 ≤ Nat.card D from Finite.one_lt_card) _).trans_lt
    (l.trans_le (Nat.factorial_le_pow _))

end QIso.Supplement.Alternating
