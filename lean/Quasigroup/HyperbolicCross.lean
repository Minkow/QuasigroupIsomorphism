import Quasigroup.HyperbolicDisjoint

/-! Two linear supports suffice for all cross terms. The supports for the second copy are transported to ambient coordinates before taking their union. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Hyperbolic
open Parabolic
universe u v w z
variable {K : Type u} [Field K] {I : Type v} [Fintype I]
    {s : Shape K} {x y a b u v w z : V I K}
variable {g h : Aut I K} {S : List (V I K)}

variable {B : Set I} {T : List (V I K)} {P : Subgroup (Aut I K)}

theorem pull (e : Safe s g) (m : Free s (T.map g) x) : Free s T (g⁻¹ x) := by
  intro z n
  have h := m _ (List.mem_map_of_mem n)
  rw [←e.form (g⁻¹ x),cancel]
  exact h

theorem Mixed.direct (d : Mixed s P 1 S) (m : Free s S u) (n : Free s S v)
    (o : Opp u v) (f : Flat s u v) : f.aut ∈ P := by
  simpa only [one_mul,inv_one,mul_one] using d m n o f

theorem Mixed.conj (d : Mixed s P g T) (e : Safe s g)
    (m : Free s (T.map g) u) (n : Free s (T.map g) v)
    (o : Opp (g⁻¹ u) (g⁻¹ v)) (f : Flat s u v) : f.aut ∈ P := by
  have h := d (pull e m) (pull e n) o (e.inv.flat f)
  rwa [←e.inv.transport,inv_inv,←mul_assoc,←mul_assoc,mul_inv_cancel,one_mul,
    mul_inv_cancel_right] at h

def combine (s : Shape K) (B : Set I) (S T : List (V I K)) := S ++ T.map (twist s B)

theorem cross (d : Mixed s P 1 S) (e : Mixed s P (twist s B) T)
    (m : Free s (combine s B S T) x) (n : Free s (combine s B S T) y)
    (a : Zeros Bᶜ x) (b : Zeros B y) (u : Pure x) (v : Pure y) (f : Flat s x y) :
    f.aut ∈ P := by
  rcases alternate s a b u v with t|t
  · exact d.direct m.append.1 n.append.1 t f
  exact e.conj (twist_safe _ _) m.append.2 n.append.2 t f

end QIso.Hyperbolic

