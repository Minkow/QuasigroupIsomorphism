import Quasigroup.PlaneScanPick

/-! The filtered original list covers precisely the residual space of the normalized pair. The two null implications restrict independently. -/
set_option autoImplicit false
namespace QIso.PlaneScan
open CyclicScan Short Module FlagScan Schreier
universe u v w
open CyclicField FormScan
variable {G : Type u} [Group G] {X : Type v} [AddCommGroup X] [DistribMulAction G X]
    (S : List G) (D : Data G X)
set_option maxHeartbeats 720000
variable (B : FormScan.Table D.V) (U : D.V → D.V)
open Parabolic
variable {Y Z : Type v} [AddCommGroup Y] [AddCommGroup Z]
    {K : Type v} [Field K] [Module K Y] [Module K Z] {ρ : G →* AddAut Y}
    (M : Data.Model D Y K ρ) (c : K) (O : Polar.Model K Z)
    (j : Z →+ D.V) (L : List D.V) {n : ℕ}
variable {D B U M c O j L} {x y : Z} (g : Good O x y)

def down (j : Z →+ D.V) (g : Good O x y) : g.norm.part.rest →+ D.V :=
  j.comp g.norm.part.rest.subtype.toAddMonoidHom

theorem restrict (h : View D B M c O j L) :
    View D B M c g.norm.residual (down j g) (remainder D B L (j x) (j y)) := by
  refine ⟨h.nz,?_,fun a z => h.acts a z.val,fun z w => h.pair z.val w.val⟩
  intro v
  simp only [remainder,List.mem_filter,decide_eq_true_eq]
  constructor
  · rintro ⟨m,a,b⟩
    obtain ⟨z,rfl⟩ := (h.full _).mp m
    exact ⟨⟨z,(g.perpendicular _).mpr ⟨(h.perp _ _).mp a,(h.perp _ _).mp b⟩⟩,rfl⟩
  · rintro ⟨z,rfl⟩
    have k := (g.perpendicular _).mp z.property
    exact ⟨h.contains z.val,(h.perp _ _).mpr k.1,(h.perp _ _).mpr k.2⟩

theorem Sound.lower (s : Sound D U O j) :
    Sound D U g.norm.residual (down j g) := fun z => s z.val

theorem Enough.lower (a : Enough D U O j) :
    Enough D U g.norm.residual (down j g) := fun z => a z.val

end QIso.PlaneScan

