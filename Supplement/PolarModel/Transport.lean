import Supplement.PolarModel.Intertwiner
import Supplement.IsometryPerfect

/-!
# Recovering the whole group

An element is admitted if it acts through a member of the derived
isometry group with the prescribed projective image. The admitted
elements form a subgroup containing the lifted roots. Injectivity of
the intertwiner makes the matching isometry unique. Perfection makes
the resulting homomorphism surjective.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.PolarModel
open Module Subgroup Commuting
open Moving (Quasi)
universe v
variable {G V D : Type v} [Group G] [AddCommGroup V] [Field D] [Module D V]
  {ρ : G →* AddAut V} {p : ℕ}
open Polar hiding step
open PolarPair Isometry Recognition
variable {K W : Type v} [Field K] [AddCommGroup W] [Module K W]
  {O : Model K W} {x y z w a b : W}
variable {π : G →* Projectivization (fullGroup O)} {g h : G}
variable {P Q L M : Pair O}
variable {R : G →* Ops V} {r : Roots π p}
variable {v v' : V}
variable {F : W →+ V}

def admitted (π : G →* Projectivization (fullGroup O)) (ρ : G →* AddAut V) (F : W →+ V) :
    Subgroup G where
  carrier := {g | ∃ s : Recognition.Derived O, π g = project O s ∧ ∀ w, F (s.val w) = ρ g (F w)}
  one_mem' := ⟨1,by rw [map_one,map_one],fun w => by rw [map_one]; rfl⟩
  mul_mem' := by
    rintro a b ⟨s,l,m⟩ ⟨t,k,n⟩
    refine ⟨s*t,by rw [map_mul,l,k,map_mul],?_⟩
    intro w
    change F (s.val (t.val w)) = _
    rw [m,n,map_mul]
    rfl
  inv_mem' := by
    rintro a ⟨s,l,m⟩
    refine ⟨s⁻¹,by rw [map_inv,l,map_inv],?_⟩
    intro w
    rw [map_inv]
    apply (ρ a).apply_eq_iff_eq_symm_apply.mp
    change ρ a (F (s.val.symm w)) = F w
    rw [←m]
    exact congrArg F (s.val.apply_symm_apply _)

theorem match_group (k : Intertwines r ρ F) (h : Generates r) (i : Function.Injective F) :
    ∃ f : G →* Recognition.Derived O, (∀ g, π g = project O (f g)) ∧
      ∀ g w, F ((f g).val w) = ρ g (F w) := by
  have all : admitted π ρ F = ⊤ := by
    apply h
    intro x y a
    obtain ⟨s,m,t⟩ := (r.spec a).rep
    exact ⟨s,m,k.singular a t⟩
  have e (g : G) : ∃ s : Recognition.Derived O, π g = project O s ∧
      ∀ w, F (s.val w) = ρ g (F w) := (Subgroup.eq_top_iff' _).mp all g
  choose f a b using e
  have o : f 1 = 1 := by
    apply Subtype.ext
    apply LinearEquiv.ext
    intro w
    apply i
    rw [b,map_one]
    rfl
  have t (g h : G) : f (g*h) = f g * f h := by
    apply Subtype.ext
    apply LinearEquiv.ext
    intro w
    apply i
    change F ((f (g*h)).val w) = F ((f g).val ((f h).val w))
    rw [b,b,b,map_mul]
    rfl
  exact ⟨{ toFun := f, map_one' := o, map_mul' := t },a,b⟩

theorem natural [Finite K] [Finite W] [Nontrivial V] [Nontrivial G]
    (faith : Function.Injective ρ) (d : Dense ρ D)
    (h : Generates r) (u : Parallel r (op ρ)) :
    ∃ (f : G →* Recognition.Derived O) (e : W ≃+ V), Function.Surjective f ∧
      (∀ g, π g = project O (f g)) ∧ (∀ g w, e ((f g).val w) = ρ g (e w)) ∧ Intertwines r ρ e.toAddMonoidHom := by
  obtain ⟨A,k,n⟩ := intertwiner u (detects faith d h)
  have i := k.inj n
  obtain ⟨f,m,a⟩ := match_group k h i
  have full : Function.Surjective f := by
    apply MonoidHom.range_eq_top.mp
    apply Corners.whole (π := project O) _ (Isometry.perfect O (by have := r.high; omega))
    · intro z _
      obtain ⟨g,rfl⟩ := r.cover.onto z
      exact ⟨_,⟨g,rfl⟩,(m g).symm⟩
    rw [Separation.Extension.central_iff,project,QuotientGroup.ker_mk']
  obtain ⟨x,nx⟩ := n
  have st (g : G) (v : V) (mv : v ∈ A.range) : ρ g v ∈ A.range := by
    obtain ⟨w,rfl⟩ := mv
    exact ⟨_,a g w⟩
  have onto : Function.Surjective A := d.spans A.range st ⟨x,rfl⟩ nx
  exact ⟨f,AddEquiv.ofBijective A ⟨i,onto⟩,full,m,a,k⟩

end QIso.Supplement.PolarModel
