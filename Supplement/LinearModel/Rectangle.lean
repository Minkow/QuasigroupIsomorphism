import Supplement.LinearModel.Kernel

/-!
# The defining characteristic is forced

The upper rectangular radical has one free field entry for every
row-column pair. Its image in a coprime characteristic would already
generate a ring too large to act on the given additive group.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.LinearModel
open Matrix Subgroup BlockTest Steinberg Commuting
universe u v w
variable {K : Type u} [Field K] {N : Type} [Fintype N] [DecidableEq N]
  {V : Type v} [AddCommGroup V] {G : Type w} [Group G] {i j k l : N}
variable {R : SpecialLinearGroup N K →* Ops V} {x y : SpecialLinearGroup N K}
variable {M L : Type} [Fintype M] [DecidableEq M] [Fintype L] [DecidableEq L]

theorem proper_reindex (proper : R.ker ≠ ⊤) (e : M ≃ N) :
    (R.comp (reindex K e).toMonoidHom).ker ≠ ⊤ := by
  intro t
  apply proper
  apply (Subgroup.eq_top_iff' _).mpr
  intro g
  obtain ⟨x,rfl⟩ := (reindex K e).surjective g
  exact (Subgroup.eq_top_iff' _).mp t x

def rect (A : Matrix M L K) : SpecialLinearGroup (M ⊕ L) K :=
  ⟨fromBlocks 1 A 0 1,by rw [Matrix.det_fromBlocks_zero₂₁,det_one,det_one,one_mul]⟩

theorem rect_mul (A B : Matrix M L K) : rect A * rect B = rect (A+B) := by
  apply Subtype.ext
  rw [SpecialLinearGroup.coe_mul]
  simp [rect,Matrix.fromBlocks_multiply,add_comm B]

theorem rect_pow [Finite K] (A : Matrix M L K) : rect A ^ Nat.card K = 1 := by
  have u (n : ℕ) : rect A ^ n = rect (n • A) := by
    induction n with
    | zero =>
      rw [pow_zero,zero_smul]
      exact Subtype.ext Matrix.fromBlocks_one.symm
    | succ n ih => rw [pow_succ,ih,rect_mul,add_smul,one_smul]
  letI := Fintype.ofFinite K
  have d : Nat.card K • A = 0 := by
    ext i j
    rw [Matrix.smul_apply,nsmul_eq_mul,Nat.card_eq_fintype_card,FiniteField.cast_card_eq_zero,
      zero_mul,Matrix.zero_apply]
  rw [u,d]
  exact Subtype.ext Matrix.fromBlocks_one

variable [Finite K] [Finite V] (p : ℕ) [Fact p.Prime] [CharP (Ops V) p]

theorem rectangle (h : 5 ≤ Fintype.card N) (proper : R.ker ≠ ⊤)
    (e : M ⊕ L ≃ N) (i : M) (c : p.Coprime (Nat.card K)) :
    Nat.card K ^ (Nat.card L * Nat.card M) ≤ Nat.card V := by
  have a : 5 ≤ Fintype.card (M ⊕ L) := by rwa [Fintype.card_congr e]
  have t := family (i := Sum.inl i) (j := Sum.inl i) p Nat.card_pos c a
    (proper_reindex proper e) (rect (M := M) (L := L))
    (fun x y u => (Matrix.fromBlocks_inj.mp (congrArg Subtype.val u)).2.1)
    (by intro t; simp [rect])
    (fun x y => by rw [Commute,SemiconjBy,rect_mul,rect_mul,add_comm]) rect_pow
  rwa [←Nat.card_congr (Matrix.of (m := M) (n := L) (α := K)),Nat.card_fun,Nat.card_fun,
    ←pow_mul] at t

theorem defining_of_order (h : 5 ≤ Fintype.card N) (proper : R.ker ≠ ⊤)
    {b t : ℕ} (big : Nat.card V ^ t < Nat.card K ^ b)
    (v : b ≤ (Fintype.card N - Fintype.card N/2) * (Fintype.card N/2) * t) : CharP K p := by
  have d : p ∣ Nat.card K := by
    by_contra c
    let n := Fintype.card N
    let e : Fin (n/2) ⊕ Fin (n-n/2) ≃ N :=
      Fintype.equivOfCardEq (by rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin]; omega)
    have m := rectangle p h proper e ⟨0,by dsimp [n]; omega⟩
      ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr c)
    rw [Nat.card_fin,Nat.card_fin] at m
    have t := Nat.pow_le_pow_left m t
    rw [←pow_mul] at t
    exact big.not_ge ((Nat.pow_le_pow_right Nat.card_pos v).trans t)
  letI := Fintype.ofFinite K
  obtain ⟨r,k,s,z,f⟩ := FiniteField.card' K
  rw [Nat.card_eq_fintype_card,f] at d
  rwa [(Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) z).mp
    ((Fact.out : p.Prime).dvd_of_dvd_pow d)]

theorem defining (h : 5 ≤ Fintype.card N) (proper : R.ker ≠ ⊤)
    (big : Nat.card V ^ 19 < Nat.card K ^ (Fintype.card N ^ 2)) : CharP K p := by
  apply defining_of_order p h proper big
  let n := Fintype.card N
  change n ^ 2 ≤ (n-n/2)*(n/2)*19
  have l : 5 ≤ n := h
  nlinarith [Nat.mul_le_mul (show n ≤ 3*(n-n/2) by omega) (show n ≤ 3*(n/2) by omega)]

end QIso.Supplement.LinearModel
