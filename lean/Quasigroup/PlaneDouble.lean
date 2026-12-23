import Quasigroup.CubeRootAction
import Quasigroup.PlaneSigns

/-! An integral two-coordinate extension supplies cube roots of unity.
All original operators act diagonally on the two copies. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Planes
universe u v w z
variable {I : Type u} {K : Type v}

local notation "End" => AddMonoid.End
variable {D : Type w} {M : Type z} [AddCommGroup M]
    {a : D → End M} {r : K → End M} {v : M}

def dup (x : End M) : End (M × M) :=
  AddMonoidHom.mk' (fun u => (x u.1,x u.2)) (by intro y z; simp)

def spin (M : Type z) [AddCommGroup M] : End (M × M) :=
  AddMonoidHom.mk' (fun u => (-u.2,u.1-u.2)) (by
    intro y z
    apply Prod.ext <;> simp only [Prod.fst_add,Prod.snd_add] <;> abel)

theorem root (M : Type z) [AddCommGroup M] : Root (spin M) where
  third := by
    apply AddMonoidHom.ext
    rintro ⟨x,y⟩
    change (-(-y-(x-y)), -(x-y)-(-y-(x-y))) = (x,y)
    exact Prod.ext (by dsimp; abel) (by dsimp; abel)
  sum := by
    apply AddMonoidHom.ext
    rintro ⟨x,y⟩
    change (-(x-y),-y-(x-y)) + (-y,x-y) + (x,y) = 0
    apply Prod.ext <;> simp only [Prod.fst_add,Prod.snd_add,Prod.fst_zero,Prod.snd_zero] <;> abel

theorem diag_comm (x : End M) : Commute (dup x) (spin M) := by
  apply AddMonoidHom.ext
  rintro ⟨y,z⟩
  change (x (-z),x (y-z)) = (-x z,x y-x z)
  rw [map_neg,map_sub]

theorem dup_mul (x y : End M) : dup (x*y) = dup x*dup y := rfl
theorem dup_sub (x y : End M) : dup (x-y) = dup x-dup y := rfl

theorem injective : Function.Injective (dup (M := M)) := by
  intro x y e
  apply AddMonoidHom.ext
  intro v
  exact congrArg (fun a : End (M × M) => (a (v,0)).1) e

theorem lift_comm {x y : End M} (e : Commute x y) : Commute (dup x) (dup y) :=
  congrArg dup e.eq

theorem Permutes.cubic (d : Permutes a) : Relabel (fun i => dup (a i)) (hue (spin M)) := by
  intro σ
  obtain ⟨s,p,q⟩ := d σ
  refine ⟨dup s,?_,fun i => congrArg dup (q i),fun k => (Root.commutes (diag_comm s) k).symm⟩
  intro x y e
  exact Prod.ext (p (congrArg Prod.fst e)) (p (congrArg Prod.snd e))

variable {A : PairIndex I → End M}

theorem third [Fintype I] [Finite M] {p d : ℕ} (prime : Nat.Prime p) (order : Nat.card M = p^d)
    (away : 3 ≠ p) (e : ∀ i j, Commute (A i) (A j)) (cube : ∀ i, A i*A i*A i = 1)
    (perm : Permutes A) (small : (Nat.card M)^2 < p^(Fintype.card I ^ 2))
    {i j : I} (ne : i ≠ j) :
    (A (false,i)-A (true,i)) * (A (false,j)-A (true,j)) = 0 := by
  have cardinal : Nat.card (M × M) = Nat.card M ^ 2 := by rw [Nat.card_prod,pow_two]
  have size : Nat.card (M × M) = p^(d*2) := by rw [cardinal,order,pow_mul]
  have h : Nat.Coprime 3 (Nat.card (M × M)) := by
    rw [size]
    exact ((Nat.coprime_primes Nat.prime_three prime).mpr away).pow_right _
  have co (i j) := lift_comm (e i j)
  have t (i) : dup (A i)*dup (A i)*dup (A i) = 1 := congrArg dup (cube i)
  have spec := (root M).spectrum h co t (fun i => diag_comm (A i))
  have eq := mixed_zero spec perm.cubic prime size (cardinal.trans_lt small)
    (fun k => pure_three h (t _) (t _) (co _ _)) ne
  exact injective eq

end QIso.Planes
