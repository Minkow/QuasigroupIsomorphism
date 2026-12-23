import Quasigroup.CubicSquare

/-! A nonzero abelian p-group has nonzero fixed points under a
p-group. The resulting quotient has strictly smaller p-length. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Cross
open Subgroup Separation
universe u v w
variable {G : Type u} [Group G] {A B H R : Subgroup G}

local notation "End" => AddMonoid.End
variable {M : Type u} [AddCommGroup M] {x y : G} {U : AddSubgroup M}

variable {p l a b : ℕ}

variable {W : Type u} [Group W] {π : G →* W}

variable {I : Type w} {s : I → G} {t : Fin 3 → G} {ρ : Rep G M} {q d : ℕ}

def additiveAction (ρ : Rep G M) : MulAction G M where
  smul g v := act ρ g v
  one_smul v := by change act ρ 1 v = v; rw [map_one]; rfl
  mul_smul x y v := act_mul ρ x y v

variable [Finite M] [Fact p.Prime]

theorem fixed_nonzero (ρ : Rep G M) (pg : IsPGroup p R)
    (order : Nat.card M = p^d) (pos : 0 < d) : fixed ρ R ≠ ⊥ := by
  letI := additiveAction (ρ.restrict R)
  have m : (0 : M) ∈ MulAction.fixedPoints R M := fun _ => map_zero _
  have dvd : p ∣ Nat.card M := order.symm ▸ dvd_pow_self p pos.ne'
  obtain ⟨v,h,ne⟩ := pg.exists_fixed_point_of_prime_dvd_card_of_fixed_point M dvd m
  have u : v ∈ fixed ρ R := fun g e => MulAction.mem_fixedPoints.mp h ⟨g,e⟩
  intro f
  rw [f,AddSubgroup.mem_bot] at u
  exact ne u.symm

theorem fixed_orders (ρ : Rep G M) (pg : IsPGroup p R)
    (order : Nat.card M = p^d) (pos : 0 < d) :
    ∃ a b : ℕ, a ≤ d ∧ b < d ∧ Nat.card (fixed ρ R) = p^a ∧
      Nat.card (M ⧸ fixed ρ R) = p^b := by
  have pp := (Fact.out : p.Prime)
  have f := (fixed ρ R).card_eq_card_quotient_mul_card_addSubgroup
  rw [order] at f
  obtain ⟨a,ha,s⟩ := (Nat.dvd_prime_pow pp).mp
    (show Nat.card (fixed ρ R) ∣ p^d by rw [f]; exact dvd_mul_left _ _)
  obtain ⟨b,_,t⟩ := (Nat.dvd_prime_pow pp).mp
    (show Nat.card (M ⧸ fixed ρ R) ∣ p^d by rw [f]; exact dvd_mul_right _ _)
  rw [s,t,←pow_add] at f
  have eq := (Nat.pow_right_injective pp.one_lt) f
  have nz : a ≠ 0 := by
    intro z
    rw [z,pow_zero] at s
    exact fixed_nonzero ρ pg order pos (AddSubgroup.card_eq_one.mp s)
  exact ⟨a,b,ha,by omega,s,t⟩

end QIso.Cross
