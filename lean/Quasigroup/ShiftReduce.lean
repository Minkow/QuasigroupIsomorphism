import Quasigroup.LiveShifts

/-! Separate primary tests on the same free index set.
The domain of every homomorphism can remain the original group. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Shifts
universe u v w r s t l
variable {G : Type u} [Group G] {A : Type v} [AddCommGroup A]
  {I : Type w} {R : Type r} [AddCommGroup R] {Z : Type s}

variable {D : Type t} [AddCommGroup D]

def Pattern.reduce (b : Pattern I R Z) (φ : R →+ D) : Pattern I D Z :=
  ⟨b.label,fun i => φ (b.time i)⟩

namespace Action
variable (P : Action G I A R) (φ : R →+ D)

def reduce : Action G I A D where
  perm := P.perm
  offset g i := φ (P.offset g i)
  compose g h i := by rw [P.compose,map_add]
  L i := φ.comp (P.L i)
  transport g := by
    obtain ⟨T,h⟩ := P.transport g
    exact ⟨T,fun i a => congrArg φ (h i a)⟩

theorem move_reduce (g : G) (v : I → R) (i : I) :
    (P.reduce φ).move g (φ ∘ v) i = φ (P.move g v i) := (map_add _ _ _).symm

theorem reduce_translation {g : G} {a : A} (fix : P.perm g = 1)
    (e : P.offset g = imageRows P.L a) :
    (P.reduce φ).perm g = 1 ∧ (P.reduce φ).offset g = imageRows (P.reduce φ).L a :=
  ⟨fix,funext fun i => congrArg φ (congrFun e i)⟩

variable {P} {b c : Pattern I R Z} {g : G}

theorem Exact.reduce (h : P.Exact b c g) :
    (P.reduce φ).Exact (b.reduce φ) (c.reduce φ) g := by
  refine ⟨h.1,fun i m => ?_⟩
  exact (congrArg φ (h.2 _ m)).trans (map_add _ _ _)

theorem target_reduce (u : G) (i : b.Open) :
    (P.reduce φ).target (b.reduce φ) (c.reduce φ) u i = φ (P.target b c u i) :=
  P.move_reduce φ u⁻¹ c.time i.val

variable (P b) (J : Subgroup G) (stable : ∀ g ∈ J, P.Labels b b g)

theorem restrict_reduce :
    (P.reduce φ).restrict (b.reduce φ) J stable = (P.restrict b J stable).reduce φ := rfl

theorem reduced_error (g : J) (i : b.Open) :
    let Q := P.restrict b J stable
    (Q.reduce φ).error (b.reduce φ).times g i = φ (Q.error b.times g i) := by
  let Q := P.restrict b J stable
  change (Q.reduce φ).move g (φ ∘ b.times) i - φ (b.times i) =
    φ (Q.move g b.times i - b.times i)
  rw [move_reduce,map_sub]

end Action
end QIso.Shifts
