import Quasigroup.CoupledAction

/-! Label each orbit by its first listed point, using generator
tours. The residual coordinate need not act faithfully. -/
set_option autoImplicit false
namespace QIso.Coupled
open Short Schreier Glue
universe u v w z r t
variable {G : Type u} [Group G] {F : Type v} [Group F] {C : Type w} [Group C]
  {Y : Type z} [MulAction G Y] [MulAction F Y] [MulAction C Y]
  {A : Type r}

namespace Action
variable [Fintype Y] [DecidableEq Y] (T : List C) (U : List Y)
    (gen : groupOf T = ⊤) (all : ∀ y, y ∈ U)

def trial (x y : Y) := (Position.locate T x y).isSome

def choose (x : Y) := (U.find? (trial T x)).getD x

include gen

theorem trial_iff (x y : Y) : trial T x y = true ↔ ∃ c : C, c • x = y := by
  rw [trial,Option.isSome_iff_exists]
  constructor
  · rintro ⟨a,e⟩
    exact ⟨a,(Position.found T e).2⟩
  rintro ⟨c,rfl⟩
  exact Position.covers T (show c ∈ groupOf T by rw [gen]; exact Subgroup.mem_top _)

theorem unchanged (c : C) (x : Y) : trial T (c • x) = trial T x := by
  funext y
  apply Bool.eq_iff_iff.mpr
  rw [trial_iff T gen,trial_iff T gen]
  constructor
  · rintro ⟨a,e⟩
    exact ⟨a*c,by rw [mul_smul,e]⟩
  rintro ⟨a,e⟩
  exact ⟨a*c⁻¹,by rw [mul_smul,inv_smul_smul,e]⟩

include all

theorem exists_choice (x : Y) : ∃ y, U.find? (trial T x) = some y :=
  Option.isSome_iff_exists.mp (List.find?_isSome.mpr
    ⟨x,all x,(trial_iff T gen _ _).mpr ⟨1,one_smul _ _⟩⟩)

theorem within (x : Y) : ∃ c : C, c • x = choose T U x := by
  obtain ⟨y,e⟩ := exists_choice T U gen all x
  rw [choose,e]
  exact (trial_iff T gen _ _).mp (List.find?_some e)

theorem same (c : C) (x : Y) : choose T U (c • x) = choose T U x := by
  obtain ⟨y,e⟩ := exists_choice T U gen all x
  rw [choose,choose,unchanged T gen,e]
  rfl

def data (a : Action G F C Y) : Data G F C Y :=
  ⟨a,choose T U,within T U gen all,same T U gen all⟩

end Action
end QIso.Coupled
