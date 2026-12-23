import Supplement.DeletedPolarization

/-!
# Exact descent criterion for the characteristic-two refinement

An even-permutation invariant refinement is unique on the augmentation
space. It factors through the fully deleted quotient precisely in odd
degree or in degree divisible by four.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Deletion
open Finset
universe u v w
variable {I : Type u} [Fintype I] {V : Type v} [AddCommGroup V] [Module (ZMod 2) V]
  {G : Type w} [Group G] {ρ : G →* AddAut V} {F : Aug (ZMod 2) I →ₗ[ZMod 2] V}

theorem unique (n : 5 ≤ Fintype.card I) (q : Aug (ZMod 2) I → ZMod 2)
    (pol : ∀ x y, q (x+y) = q x + q y + dot x y)
    (inv : ∀ σ : Equiv.Perm I, σ.sign = 1 → ∀ x, q (permute σ x) = q x) :
    q = refinement := by
  let a : Aug (ZMod 2) I →+ ZMod 2 := AddMonoidHom.mk' (fun x => q x - refinement x)
    (fun x y => by dsimp only; rw [pol,polar]; abel)
  have e := no_functional n (a.toZModLinearMap 2) (fun σ h x =>
    congrArg₂ (· - ·) (inv σ h x) (invariant σ x))
  exact funext fun x => sub_eq_zero.mp (e x)

theorem parity {n : ℕ} (even : 2 ∣ n) : 2 ∣ n.choose 2 ↔ 4 ∣ n := by
  obtain ⟨m,rfl⟩ := even
  by_cases z : m = 0
  · simp [z]
  rw [Nat.choose_two_right,mul_assoc,Nat.mul_div_cancel_left _ (by omega)]
  have h : ¬2 ∣ 2*m-1 := by omega
  rw [Nat.prime_two.dvd_mul]
  omega

theorem factors (m : Model ρ F) :
    (∃ q : V → ZMod 2, ∀ x, q (F x) = refinement x) ↔
      ¬2 ∣ Fintype.card I ∨ 4 ∣ Fintype.card I := by
  constructor
  · rintro ⟨q,h⟩
    by_cases d : 2 ∣ Fintype.card I
    · right
      let x : Aug (ZMod 2) I := ⟨fun _ => 1,(constant_iff _).mpr (Or.inl d)⟩
      have k := (m.ker x).mpr (fun _ _ => rfl)
      have u := (h x).symm.trans ((congrArg q (k.trans (map_zero F).symm)).trans (h 0))
      change pairs univ (fun _ : I => 1) = pairs univ (fun _ : I => 0) at u
      rw [constant,constant,one_pow,mul_one,zero_pow (by decide : 2 ≠ 0),mul_zero] at u
      exact (parity d).mp ((ZMod.natCast_eq_zero_iff _ _).mp u)
    exact Or.inl d
  intro div
  have agree (x y) (h : F x = F y) : refinement x = refinement y := by
    by_cases d : 2 ∣ Fintype.card I
    · have k := (m.ker (x-y)).mp (by rw [map_sub,h,sub_self])
      have b := (parity d).mpr (div.resolve_left (not_not.mpr d))
      have z : refinement (x-y) = 0 := by
        obtain ⟨i,_,_,_,_,_⟩ := three m.letters
        have c : (x-y).val = fun _ => (x-y).val i := funext fun l => k l i
        unfold refinement
        rw [c,constant,(ZMod.natCast_eq_zero_iff _ _).mpr b,zero_mul]
      have t := polar (x-y) y
      rwa [sub_add_cancel,z,zero_add,(radical _).mpr k,add_zero] at t
    rw [(injective_iff m).mpr d h]
  choose f hf using m.onto
  exact ⟨fun v => refinement (f v),fun x => agree _ x (hf _)⟩

theorem invariant_descent (m : Model ρ F) :
    (∃ q : V → ZMod 2, (∀ x y, q (F (x+y)) = q (F x) + q (F y) + dot x y) ∧
      ∀ g x, q (ρ g x) = q x) ↔ ¬2 ∣ Fintype.card I ∨ 4 ∣ Fintype.card I := by
  rw [← factors m]
  constructor
  · rintro ⟨q,pol,inv⟩
    have u := unique m.letters (fun x => q (F x)) pol (by
      intro σ h x
      obtain ⟨g,t⟩ := m.even σ h
      exact (congrArg q (t x)).trans (inv g (F x)))
    exact ⟨q,congrFun u⟩
  rintro ⟨q,h⟩
  refine ⟨q,fun x y => by rw [h,h,h,polar],fun g x => ?_⟩
  obtain ⟨y,rfl⟩ := m.onto x
  obtain ⟨σ,w⟩ := m.acts g
  rw [←w,h,h,invariant]

end QIso.Supplement.Deletion
