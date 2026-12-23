import Quasigroup.SectionCap

/-!
# Equation (8.5) and the matrix kernel on a generated table

The proof uses each nonabelian simple occurrence once. The cap applies
to the factors of the kernel and need not bound the order of that group.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Factors
open Subgroup Diagonal Equiv
universe u
variable {G : Type u} [Group G] {b : ℝ}

theorem simple_conversion [Finite G] [IsSimpleGroup G] (size : PrimitiveSize.{u})
    (na : Nonabelian G) (cap : bits G ≤ b) :
    bits G ≤ 5*Real.sqrt b * factorWeight G := by
  have p := bits_nonneg G
  have nonneg := zero_le_one.trans (factor_pos na)
  have key : Real.sqrt (bits G) ≤ 5 * factorWeight G := by
    rw [← Real.sqrt_sq (show 0 ≤ 5*factorWeight G by positivity)]
    exact Real.sqrt_le_sqrt ((square_cost size na).trans (le_of_eq (by ring)))
  calc
    _ = Real.sqrt (bits G) * Real.sqrt (bits G) := (Real.mul_self_sqrt p).symm
    _ ≤ Real.sqrt b * (5 * factorWeight G) :=
      mul_le_mul (Real.sqrt_le_sqrt cap) key (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = _ := by ring

theorem Series.conversion [fin : Finite G] {x : ℝ} (m : Series omegaWeight G x)
    (size : PrimitiveSize.{u}) (cap : Cap G b) :
    xi G ≤ 5*Real.sqrt b*x := by
  revert fin cap
  induction m with
  | nil =>
    intro _ _
    rw [xi_abelian (fun x y => Subsingleton.elim _ _),mul_zero]
  | @step G T _ _ _ a q onto _ ih =>
    intro fin cap
    haveI := Finite.of_surjective _ onto
    have step : xi T ≤ 5 * Real.sqrt b * omegaWeight.value T := by
      by_cases na : Nonabelian T
      · rw [xi_simple na]
        exact simple_conversion size na ((cap.image q onto).simple na)
      · have comm (x y : T) : x*y = y*x := by
          by_contra h
          exact na ⟨x,y,h⟩
        change xi T ≤ 5 * Real.sqrt b * factorWeight T
        rw [xi_abelian comm,factorWeight,if_neg na,mul_zero]
    rw [xi_extension q onto,mul_add]
    exact add_le_add (ih (cap.restrict q.ker.subtype q.ker.subtype_injective)) step

theorem h29 [Finite G] (size : PrimitiveSize.{u}) (cap : Cap G b) :
    xi G ≤ 5*Real.sqrt b*omegaSum G :=
  (omegaWeight.series G).conversion size cap

theorem kernel_mass [Finite G] {α : Type u} [Fintype α] [Nonempty α]
    {a c d : ℝ} (maroti : PrimitivePrice.{u}) (jp : PrimitiveLinear.{u} a)
    (schreier : Schreier.{u}) (size : PrimitiveSize.{u})
    (P : Table α) (ρ : G →* Perm α) (faithful : Function.Injective ρ)
    (acts : ∀ g, P.Iso P (ρ g)) (cap : Cap G (c*d))
    (hd : Real.logb 2 (Fintype.card α) ≤ d) (hc : 0 ≤ c) :
    xi G ≤ 5*tableConstant a*Real.sqrt c*(d*Real.sqrt d) := by
  have pos : 0 ≤ tableConstant a := by
    unfold tableConstant
    have := linear_pos a
    positivity
  have w := (table_mass maroti jp schreier P ρ faithful acts).trans
    (mul_le_mul_of_nonneg_left hd pos)
  exact (h29 size cap).trans ((mul_le_mul_of_nonneg_left w
    (by positivity : 0 ≤ 5*Real.sqrt (c*d))).trans
      (le_of_eq (by rw [Real.sqrt_mul hc]; ring)))

end QIso.Factors
