import Quasigroup.ScalarOrbitGoal

/-! Use inverse pullback for the left action. Once the polarization has been fixed, both the difference cocycle and the required offset are additive, including at the prime two. -/
set_option autoImplicit false
namespace QIso.ScalarOrbit
open Short Glue Schreier Flatten
universe u v w a b i j
variable {G : Type u} [Group G] {X : Type v} [AddCommGroup X] [DistribMulAction G X]
    {Y : Type w} [AddCommGroup Y] {n : ℕ}
variable (q r : Scalar X n)

def difference (g : G) (x : X) := q.value (g⁻¹ • x) - q.value x

theorem cocycle (g h : G) (x : X) :
    difference q (g*h) x = difference q g x + difference q h (g⁻¹ • x) := by
  simp only [difference,mul_inv_rev,mul_smul]
  abel

theorem inv_polar {g : G} (h : g ∈ (base q r G).source) (x y : X) :
    q.polar (g⁻¹ • x) (g⁻¹ • y) = q.polar x y := by
  have a := (basic q q g).mp h (g⁻¹ • x) (g⁻¹ • y)
  rwa [smul_inv_smul,smul_inv_smul] at a

def linear {g : G} (h : g ∈ (base q r G).source) : X →+ ZMod n :=
  AddMonoidHom.mk' (difference q g) (by
    intro x y
    unfold difference
    rw [smul_add,q.expand,q.expand,inv_polar q r h]
    abel)

def offset {u : G} (h : (base q r G).accepts u) : X →+ ZMod n :=
  AddMonoidHom.mk' (fun x => r.value (u • x) - q.value x) (by
    intro x y
    dsimp only
    rw [smul_add,r.expand,q.expand,(basic q r u).mp h]
    abel)

theorem lift {u g : G} (h : (base q r G).accepts u) (v : g ∈ (base q r G).source) :
    (exact q r G).accepts (u*g) ↔ linear q r v = offset q r h := by
  constructor
  · intro a
    ext x
    change q.value (g⁻¹ • x) - q.value x = r.value (u • x) - q.value x
    rw [a,mul_smul,smul_inv_smul]
  intro a x
  have eq := DFunLike.congr_fun a (g • x)
  change q.value (g⁻¹ • g • x) - q.value (g • x) =
    r.value (u • g • x) - q.value (g • x) at eq
  rwa [inv_smul_smul,sub_left_inj,← mul_smul] at eq

end QIso.ScalarOrbit

