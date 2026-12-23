import Supplement.QuadraticCoordinates

/-!
# Similarity from dimension and Witt type

No classification of quadratic forms is used as an external input.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Quadratic
open Module Polar Sesqui
universe u v
variable {K V : Type u} [Field K] [AddCommGroup V] [Module K V]
  {L W : Type v} [Field L] [AddCommGroup W] [Module L W]
  {O : Model K V} {D : Model L W}

theorem small_line [Finite V] (m : O.marked = true) (d : finrank K V = 1) :
    Anisotropic O := by
  by_contra h
  obtain ⟨P⟩ := of_singular m h
  have := P.rank
  omega

theorem coordinates [Finite K] [Finite L] [Finite V] [Finite W]
    (τ : K ≃+* L) (m : O.marked = true) (s : D.marked = true)
    (eq : finrank K V = finrank L W) (same : Split K O.q ↔ Split L D.q) :
    Similar O D τ := by
  generalize bound : finrank K V = n at *
  rw [← bound] at eq
  induction n using Nat.strong_induction_on generalizing V W with
  | h n ih =>
    by_cases z : finrank K V = 0
    · letI : FiniteDimensional K V := Module.Finite.of_finite
      letI : Subsingleton V := finrank_zero_iff.mp z
      refine ⟨matchingBasis τ eq,1,rfl,fun x => ?_⟩
      rw [Subsingleton.elim x 0,map_zero,zero m,zero s,map_zero,mul_zero]
    by_cases one : finrank K V = 1
    · exact line τ m s one eq (small_line m one) (small_line s (eq.symm.trans one))
    by_cases lone : Anisotropic O ∨ Anisotropic D
    · have d : finrank K V = 2 := by
        rcases lone with a|a
        · have := small m a
          omega
        have := small s a
        omega
      have t := eq.symm.trans d
      have u : Anisotropic O ↔ Anisotropic D := by
        have := (at_two m d).symm.trans (same.trans (at_two s t))
        exact not_iff_not.mp this
      exact plane τ m s d t (lone.elim id u.mpr) (lone.elim u.mp id)
    obtain ⟨a,b⟩ := not_or.mp lone
    obtain ⟨P⟩ := of_singular m a
    obtain ⟨R⟩ := of_singular s b
    have r := P.rank
    have t := R.rank
    have rest := (split_rest P m).trans (same.trans (split_rest R s).symm)
    obtain ⟨F,c,hF,hit⟩ := ih (finrank K P.part.rest) (by omega)
      (O := P.residual) (D := R.residual) m s rest rfl (by omega)
    subst τ
    exact ⟨joinPlanes P R c F,c,rfl,join_quadratic P R c F m s hit⟩

theorem common [Finite K] [Finite L] [Finite V] [Finite W]
    (τ : K ≃+* L) {B : Form K V} {E : Form L W} {q : V → K} {r : W → L}
    (b : QuadraticData B q) (e : QuadraticData E r)
    (eq : finrank K V = finrank L W) (hi : 0 < finrank K V) (same : Split K q ↔ Split L r) :
    inCommon (quadraticGroup K q) (quadraticGroup L r) := by
  letI : Nontrivial V := finrank_pos_iff.mp hi
  letI : Nontrivial W := finrank_pos_iff.mp (eq ▸ hi : 0 < finrank L W)
  let M := Symmetry.refined B q b.homogeneous b.polar
  let N := Symmetry.refined E r e.homogeneous e.polar
  obtain ⟨F,c,hF,hit⟩ := coordinates (O := M) (D := N) τ rfl rfl eq same
  subst τ
  exact F.quadratic c.ne_zero hit

end QIso.Supplement.Quadratic
