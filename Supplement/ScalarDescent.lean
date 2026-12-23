import Supplement.MatrixUnits
import Supplement.PerfectImages

/-!
# Descent from equality of projective images

Project from the common extended space by a linear functional chosen
to be nonzero on one natural vector. Irreducibility on the source uses
a matrix unit with arbitrary coefficients. The target uses the original
density hypothesis. This route needs no identification of trace fields.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement
open Module Subgroup Separation
universe u v w t
variable {G : Type u} [Group G] {D V : Type v} [Field D] [AddCommGroup V] [Module D V]
  {K W : Type t} [Field K] [AddCommGroup W] [Module K W]
  {C Z : Type w} [Field C] [Algebra D C] [Algebra K C] [AddCommGroup Z] [Module C Z]
  {ρ : G →* AddAut V} {T : Subgroup (W ≃ₗ[K] W)}
  {α : G →* (Z ≃ₗ[C] Z)} {β : T →* (Z ≃ₗ[C] Z)}
  {A : ScalarChart D V C Z} {B : ScalarChart K W C Z}

theorem ScalarChart.dimension (A : ScalarChart D V C Z) :
    finrank D V = finrank C Z := by
  rw [A.base.finrank_eq,A.ext.finrank_eq,finrank_pi,finrank_pi]

theorem extension_injective (b : B.Extends (additive T.subtype) β) :
    Function.Injective β := by
  intro g h e
  apply Subtype.ext
  apply LinearEquiv.ext
  intro x
  exact B.injective ((b g x).symm.trans ((congrArg (fun z : Z ≃ₗ[C] Z => z (B.incl x)) e).trans
    (b h x)))

theorem extension_irreducible (a : A.Extends ρ α)
    (b : B.Extends (additive T.subtype) β) (d : Dense ρ D)
    (sub : α.range ≤ β.range) :
    IrreducibleOver K (additive T.subtype) := by
  apply B.descend b
  intro U h
  apply A.absolute a d U
  intro g z hz
  change α g z ∈ U
  obtain ⟨u,t⟩ := sub ⟨g,rfl⟩
  rw [←t]
  exact h _ z hz

theorem project_intertwines (a : A.Extends ρ α)
    (b : B.Extends (additive T.subtype) β) (lin : ∀ g (c : D) x, ρ g (c • x) = c • ρ g x)
    (q : G →* T) (eq : ∀ g, β (q g) = α g) (l : C →ₗ[D] D)
    (g : G) (x : W) : A.proj l (B.incl ((q g).val x)) = ρ g (A.proj l (B.incl x)) := by
  let f : V ≃ₗ[D] V := { ρ g with map_smul' := lin g }
  have e : B.incl ((q g).val x) = α g (B.incl x) := (b _ _).symm.trans
    (DFunLike.congr_fun (eq g) _)
  rw [e]
  exact A.intertwine l f (α g) (a g) _

theorem scalar_descent [Nontrivial W] (a : A.Extends ρ α)
    (b : B.Extends (additive T.subtype) β)
    (d : Dense ρ D) (lin : ∀ g (c : D) x, ρ g (c • x) = c • ρ g x)
    (unit : MatrixUnit T) (gperf : Perfect (⊤ : Subgroup G)) (tperf : Perfect (⊤ : Subgroup T))
    (h : ProjectivelyEqual α.range β.range) :
    ∃ (q : G →* T) (e : W ≃+ V), Function.Surjective q ∧
      ∀ g x, e ((q g).val x) = ρ g (e x) := by
  obtain ⟨q,onto,eq⟩ := compare_images α β gperf tperf h (extension_injective b)
  obtain ⟨x,nx⟩ := exists_ne (0 : W)
  obtain ⟨l,n⟩ := A.detect (z := B.incl x) (fun t =>
    nx (B.injective (t.trans (map_zero B.incl).symm)))
  let f := (A.proj l).comp B.incl
  have equiv (g : G) (x : W) : f ((q g).val x) = ρ g (f x) :=
    project_intertwines a b lin q eq l g x
  have st : Stable T f.ker := by
    intro g hg y hy
    obtain ⟨r,e⟩ := onto ⟨g,hg⟩
    have s := equiv r y
    rw [e,AddMonoidHom.mem_ker.mp hy,map_zero] at s
    exact AddMonoidHom.mem_ker.mpr s
  have inj : Function.Injective f := by
    apply (injective_iff_map_eq_zero _).mpr
    intro y hy
    by_contra nz
    have k := unit.simple (extension_irreducible a b d (by
      rintro _ ⟨g,rfl⟩
      exact ⟨q g,eq g⟩)) st (x := y)
      (AddMonoidHom.mem_ker.mpr hy) nz
    exact n (AddMonoidHom.mem_ker.mp (show x ∈ f.ker by rw [k]; trivial))
  have im (g : G) (y : V) (hy : y ∈ f.range) : ρ g y ∈ f.range := by
    obtain ⟨z,rfl⟩ := hy
    exact ⟨_,equiv g z⟩
  have surj : Function.Surjective f := d.spans f.range im ⟨x,rfl⟩ n
  exact ⟨q,AddEquiv.ofBijective f ⟨inj,surj⟩,onto,equiv⟩

end QIso.Supplement
