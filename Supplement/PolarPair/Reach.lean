import Supplement.PolarPair.Arms

/-!
# From two jump lengths to the entire cycle

The relation recording full root groups is transitive. A step
available at every vertex is reversible by finiteness, even when
the step length is not relatively prime to the size of the cycle.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.PolarPair
open Module Submodule Subgroup Recognition Isometry
open Polar hiding step
universe v
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
  {O : Model K V} {x y z w : V} {t d : K}
  {g h : V ≃ₗ[K] V} {H : Subgroup (V ≃ₗ[K] V)}
open Trim
variable {n : ℕ} {C : Chart O n} {i j : Fin n}
open Steinberg BlockTest.Standard
attribute [local instance] naturalAction
variable {A : Matrix.SpecialLinearGroup (Fin n) K} {σ : Equiv.Perm (Fin n)} {f : Fin n → Kˣ}
  {room : 5 ≤ Fintype.card (Fin n)}

variable {m : 16 ≤ n} {s : ℕ}
open BlockTest
variable {L : Subgroup (Matrix.SpecialLinearGroup (Fin n) K)} {k : Fin n}

def Reach (L : Subgroup (Matrix.SpecialLinearGroup (Fin n) K)) (i j : Fin n) : Prop :=
  ∀ h : i ≠ j, ∀ a, move K h a ∈ L

theorem Reach.refl (L : Subgroup (Matrix.SpecialLinearGroup (Fin n) K)) (i : Fin n) : Reach L i i :=
  fun h => (h rfl).elim

theorem Reach.trans (a : Reach L i j) (b : Reach L j k) : Reach L i k := by
  by_cases e : i = j
  · subst i; exact b
  by_cases u : j = k
  · subst k; exact a
  intro t c
  rw [←mul_one c,←across t e u]
  exact closed (a e _) (b u _)

theorem reverse_step (r : ∀ i, Reach L i (σ i)) (i : Fin n) : Reach L (σ i) i := by
  have p (j : Fin n) (a : ℕ) : Reach L j ((σ^a) j) := by
    induction a with
    | zero => rw [pow_zero]; exact Reach.refl L _
    | succ a ih => rw [pow_succ',Equiv.Perm.mul_apply]; exact ih.trans (r _)
  have z := p (σ i) (orderOf σ - 1)
  rw [←Equiv.Perm.mul_apply,←pow_succ,Nat.sub_add_cancel (orderOf_pos σ),
    pow_orderOf_eq_one,Equiv.Perm.one_apply] at z
  exact z

theorem adjacent (r : ∀ i, Reach L i ((σ^3) i)) (q : ∀ i, Reach L i ((σ^4) i)) (i : Fin n) :
    Reach L i (σ i) := by
  have u := q i
  rw [show σ^4 = σ^3 * σ from pow_succ σ 3,Equiv.Perm.mul_apply] at u
  exact u.trans (reverse_step r (σ i))

theorem all_from_jumps (m : 16 ≤ n) (a : ∀ i, Reach L i ((finRotate n^3) i))
    (b : ∀ i, Reach L i ((finRotate n^4) i)) : L = ⊤ := by
  have d (i : Fin n) : i ≠ finRotate n i := by
    have p : i ∈ (finRotate n).support := by rw [support_finRotate_of_le (by omega)]; simp
    exact (Equiv.Perm.mem_support.mp p).symm
  exact LinearPair.close (cyclic (by omega)) d fun i => adjacent a b i (d i)

theorem Reach.advance (w : Weights (LinearPair.std K room) A σ f)
    (h : A ∈ L) (r : Reach L i j) : Reach L (σ i) (σ j) := by
  intro t a
  have e : i ≠ j := fun q => t (congrArg σ q)
  have u := LinearPair.advance room w h e (r e (a * (f j : K) / (f i : K)))
  rwa [show (f i : K) * (a * (f j : K) / (f i : K)) / (f j : K) = a by field_simp] at u

theorem every_jump (m : 16 ≤ n) (w : Weights (LinearPair.std K room) A (finRotate n) f)
    (h : A ∈ L) (r : Reach L i ((finRotate n^s) i)) :
    ∀ j, Reach L j ((finRotate n^s) j) := by
  refine LinearPair.along (cyclic (by omega : 2 ≤ n)) i (fun j => Reach L j ((finRotate n^s) j))
    r ?_
  intro j q
  rw [←Equiv.Perm.mul_apply,pow_mul_comm',Equiv.Perm.mul_apply]
  exact q.advance w h

end QIso.Supplement.PolarPair
