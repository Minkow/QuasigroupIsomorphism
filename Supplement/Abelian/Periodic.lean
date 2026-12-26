import Supplement.Abelian.Fixed

/-!
# Coprime torsion and the ring it generates

On a commuting family of exponent prime to the characteristic, a
single positive iterate of Frobenius fixes every generator. It fixes
the whole ring, including differences of arbitrary sums of products.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Commuting
universe u v w
variable {V : Type u} [AddCommGroup V] {G : Type v} [Group G]

theorem act_mul (a b : Ops V) (v : V) : (a*b) v = a (b v) := rfl

theorem char_ops (p : ℕ) [Fact p.Prime] (D : Type w) [Field D] [CharP D p]
    [Module D V] [Nontrivial V] : CharP (Ops V) p := by
  obtain ⟨x,n⟩ := exists_ne (0 : V)
  haveI : Nontrivial (Ops V) := ⟨⟨1,0,fun e => n (DFunLike.congr_fun e x)⟩⟩
  apply (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).mpr
  apply AddMonoidHom.ext
  intro v
  rw [AddMonoid.End.natCast_apply,←Nat.cast_smul_eq_nsmul D,CharP.cast_eq_zero D p,zero_smul]
  rfl

def op (ρ : G →* AddAut V) : G →* Ops V where
  toFun g := (ρ g).toAddMonoidHom
  map_one' := by rw [map_one]; rfl
  map_mul' a b := by rw [map_mul]; rfl

theorem op_apply (ρ : G →* AddAut V) (g : G) (v : V) : op ρ g v = ρ g v := rfl

theorem periodic {R : Type w} [Monoid R] {n p : ℕ} (c : p.Coprime n)
    {a : R} (h : a ^ n = 1) : a ^ (p ^ n.totient) = a := by
  have m := Nat.ModEq.of_dvd (orderOf_dvd_of_pow_eq_one h) (Nat.ModEq.pow_totient c)
  rw [←pow_mod_orderOf,show _ % orderOf a = _ from m,pow_mod_orderOf,pow_one]

theorem square {a : Ops V} {m : ℕ} (b : 1 < m) (h : a ^ m = a) (v : V)
    (x : a (a v) = 0) : a v = 0 := by
  conv_lhs => rw [←h,show m = m - 2 + (1+1) by omega, pow_add,pow_add,pow_one,
    act_mul,act_mul,x,map_zero]

variable (S : Set (Ops V))

theorem compatible (h : ∀ a ∈ S, ∀ b ∈ S, Commute a b) :
    Compatible (Subring.closure S).toAddSubgroup := by
  letI := Subring.closureCommRingOfComm (s := S) (fun a m b k => (h a m b k).eq)
  intro a m b k
  exact congrArg Subtype.val (mul_comm (⟨a,m⟩ : Subring.closure S) ⟨b,k⟩)

variable (p : ℕ) [Fact p.Prime] [CharP (Ops V) p] {n : ℕ}

theorem regular (h : ∀ a ∈ S, ∀ b ∈ S, Commute a b) (pos : 0 < n) (c : p.Coprime n)
    (tors : ∀ a ∈ S, a ^ n = 1) : Regular (Subring.closure S).toAddSubgroup := by
  have b := Nat.one_lt_pow (Nat.totient_pos.mpr pos).ne' (Fact.out : p.Prime).one_lt
  have z : (0 : Ops V) ^ (p ^ n.totient) = 0 := zero_pow (by omega)
  have t := compatible S h
  intro a m
  apply square b
  change a ∈ Subring.closure S at m
  induction m using Subring.closure_induction with
  | mem x hx => exact periodic c (tors x hx)
  | zero => exact z
  | one => exact one_pow _
  | add x y xm ym ih jh =>
    rw [add_pow_char_pow_of_commute _ _ (t x xm y ym),ih,jh]
  | neg x xm ih =>
    simpa only [z,ih,zero_sub] using sub_pow_char_pow_of_commute p n.totient (Commute.zero_left x)
  | mul x y xm ym ih jh => rw [(t x xm y ym).mul_pow,ih,jh]

theorem bound [Finite V] (h : ∀ a ∈ S, ∀ b ∈ S, Commute a b) (pos : 0 < n) (c : p.Coprime n)
    (tors : ∀ a ∈ S, a ^ n = 1) : Nat.card (Subring.closure S) ≤ Nat.card V :=
  count _ (compatible S h) (regular S p h pos c tors)

end QIso.Supplement.Commuting
