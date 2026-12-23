import Quasigroup.CrossPairs

/-! Conjugating a group operator reads one bit. The eigenvalue
in this calculation is left multiplication by the central group operator. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Cross
open Subgroup Separation
universe u v w
variable {G : Type u} [Group G] {A B H R : Subgroup G}

local notation "End" => AddMonoid.End
variable {M : Type v} [AddCommGroup M] {x y : G} {U : AddSubgroup M}

variable {p l a b : ℕ}

variable {I : Type w} {t : G}

variable (ρ : Rep G M)

def difference (t : G) : End (End M) :=
  AddMonoidHom.mk' (fun X => (act ρ t-1)*X) (fun _ _ => mul_add ..)

theorem power_read (n : ℕ) (X : End M) :
    (difference ρ t ^ n) X = (act ρ t-1)^n*X := by
  induction n with
  | zero => rw [pow_zero,pow_zero,one_mul]; rfl
  | succ n ih =>
    rw [pow_succ',pow_succ',AddMonoid.End.coe_mul,Function.comp_apply,ih,mul_assoc]
    rfl

theorem commutes (x : G) (e : Commute x t) :
    Commute (act (adj ρ) x-1) (difference ρ t) := by
  apply Commute.sub_left _ (Commute.one_left _)
  apply AddMonoidHom.ext
  intro v
  change act (adj ρ) x ((act ρ t-1)*v) = (act ρ t-1)*act (adj ρ) x v
  rw [conjugate,conjugate,←mul_assoc,((e.map (act ρ)).sub_right (Commute.one_right _)).eq]
  simp only [mul_assoc]

theorem reads_bit (x y : G) (u : Bool) (e : x*y*x⁻¹ = if u then t*y else y) :
    (act (adj ρ) x-1) (act ρ y) = if u then difference ρ t (act ρ y) else 0 := by
  change act (adj ρ) x (act ρ y) - act ρ y = _
  rw [on_element,e]
  cases u
  · exact sub_self _
  change act ρ (t*y) - act ρ y = (act ρ t-1)*act ρ y
  rw [map_mul,sub_mul,one_mul]

theorem survives (cop : Nat.Coprime p l) (tor : ∀ X : End M, l • X = 0)
    (per : t^p = 1) (m : t ∉ ρ.ker) (y : G) (n : ℕ) :
    (difference ρ t ^ n) (act ρ y) ≠ 0 := by
  have near : act ρ t ^ p = 1 := by rw [←map_pow,per,map_one]
  have nz : act ρ t ≠ 1 := fun e => m ((act_iff _ _).mp e)
  intro e
  rw [power_read] at e
  have h := congrArg (fun v => v * act ρ y⁻¹) e
  dsimp only at h
  rw [mul_assoc,←map_mul,mul_inv_cancel,map_one,mul_one,zero_mul] at h
  exact persists cop tor near nz n (by rw [pow_succ,h,zero_mul])

variable [Fintype I]

theorem Pairs.binary (P : Pairs t I) (cop : Nat.Coprime p l)
    (tor : ∀ X : End M, l • X = 0) (per : t^p = 1) (m : t ∉ ρ.ker) :
    ∃ x, Binary (difference ρ t) (fun i => act (adj ρ) (P.left i)-1) x := by
  choose y h using P.code
  exact ⟨fun c => act ρ (y c),fun i => commutes ρ _ (P.lt i),
    fun i c => reads_bit ρ _ _ _ (h c i),fun c => survives ρ cop tor per m (y c)⟩

theorem Pairs.must_fix [Finite M] (P : Pairs t I) (cop : Nat.Coprime p l) (size : Small M l a) (per : t^p = 1)
    (many : a*a < 2^Fintype.card I) : t ∈ ρ.ker := by
  by_contra m
  haveI := finite_end M
  have e := size.end_size
  obtain ⟨_,h⟩ := P.binary ρ cop e.kills per m
  exact (Nat.pow_lt_pow_right (by decide : 1 < 2) many).not_ge (h.count.trans e.size)

end QIso.Cross
