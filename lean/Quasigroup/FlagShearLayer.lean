import Quasigroup.FlagShearNormal

/-! Products add modulo twice the distance. This proves both the commutator and the exponent conditions without choosing coordinates on the quotient. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FlagShear
open Carry Wiring Shifts Short Schreier
universe u v w z
variable {G : Type u} [Group G] {I : Type v} {A : I → Axis.{w}} {ρ : G →* Changes A}
  {h s t n d : ℕ}
namespace Filtration
variable (F : Filtration A ρ h) {g f : G}

theorem comm (a : g ∈ F.level s) (b : f ∈ F.level s) :
    (g*f)/(f*g) ∈ F.level (2*s) := by
  apply F.quotient
  intro i j x hx
  have q := (F.cut i j).sub_mem (F.linearize a b i j x hx) (F.linearize b a i j x hx)
  convert q using 1
  abel

theorem powers (a : g ∈ F.level s) (i : I) (j : ℕ) (x : (A i).V)
    (hx : x ∈ F.cut i (j+2*s)) (r : ℕ) :
    (ρ (g^r) i x - x) - r • (ρ g i x - x) ∈ F.cut i j := by
  induction r with
  | zero =>
    rw [pow_zero,map_one,zero_smul]
    change (x-x)-0 ∈ _
    simp
  | succ r ih =>
    have u := F.linearize ((F.level s).pow_mem a r) a i j x hx
    rw [pow_succ,add_smul,one_smul]
    convert (F.cut i j).add_mem u ih using 1
    abel

theorem exponent (a : g ∈ F.level s) (multiple : ∀ i, (A i).p ∣ n) :
    g^n ∈ F.level (2*s) := by
  intro i j x hx
  have t := F.powers a i j x hx n
  have z (v : (A i).V) : n • v = 0 :=
    addOrderOf_dvd_iff_nsmul_eq_zero.mp
      ((addOrderOf_dvd_iff_nsmul_eq_zero.mpr ((A i).exponent v)).trans (multiple i))
  rwa [z,sub_zero] at t

theorem section_ok (multiple : ∀ i, (A i).p ∣ n) (s : ℕ) :
    letI := F.normal (2*s)
    letI := F.normal s
    NormalSection.Abelian (F.level (2*s)) (F.level s) n := by
  exact ⟨F.antitone (by omega),fun x y => F.comm x.property y.property,
    fun x => F.exponent x.property multiple⟩

end Filtration

end QIso.FlagShear

