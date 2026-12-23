import Quasigroup.HyperbolicPair

/-! Norm-one units are quotients of conjugates. The two choices 1 and a moved element also cover characteristic two. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Hyperbolic
open Parabolic
universe u v w z
variable {K : Type u} [Field K] {s : Shape K}

def Twisted (s : Shape K) := ∃ t, s.σ t ≠ t

theorem phase_element (t : Twisted s) (x : K) (n : x * s.σ x = 1) :
    ∃ y : K, y ≠ 0 ∧ x * s.σ y = y := by
  have ne : ∃ a, a+x*s.σ a ≠ 0 := by
    by_contra! h
    have e := h 1
    rw [map_one,mul_one] at e
    have p : x = -1 := eq_neg_of_add_eq_zero_left (by rwa [add_comm])
    obtain ⟨a,u⟩ := t
    have f := h a
    rw [p,neg_one_mul,←sub_eq_add_neg] at f
    exact u (sub_eq_zero.mp f).symm
  obtain ⟨a,e⟩ := ne
  exact ⟨_,e,by rw [map_add,map_mul,s.invol,mul_add,←mul_assoc x (s.σ x),n,one_mul,add_comm]⟩

def normU (s : Shape K) : Kˣ →* Kˣ := (MonoidHom.id _) * (Units.map s.σ.toMonoidHom)
def divU (s : Shape K) : Kˣ →* Kˣ := (MonoidHom.id _) / (Units.map s.σ.toMonoidHom)

theorem normU_val (s : Shape K) (x : Kˣ) :
    (normU s x : K) = (x : K) * s.σ x := rfl

theorem divU_val (s : Shape K) (x : Kˣ) :
    (divU s x : K) = (x : K) / s.σ x := by
  change (x:K) * ↑(Units.map s.σ.toMonoidHom x)⁻¹ = _
  rw [Units.val_inv_eq_inv_val,div_eq_mul_inv]
  rfl

theorem divU_iff (s : Shape K) (x : Kˣ) : x ∈ (divU s).ker ↔ s.σ x = (x : K) := by
  rw [MonoidHom.mem_ker,←Units.val_inj,divU_val,Units.val_one,
    div_eq_iff ((map_ne_zero s.σ).mpr x.ne_zero),one_mul,eq_comm]

theorem normU_iff (s : Shape K) (x : Kˣ) : x ∈ (normU s).ker ↔ (x:K) * s.σ x = 1 := by
  rw [MonoidHom.mem_ker,←Units.val_inj,normU_val,Units.val_one]

end QIso.Hyperbolic

