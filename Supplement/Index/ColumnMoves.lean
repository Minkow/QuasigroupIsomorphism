import Supplement.Index.Column

/-!
# Moving a column while fixing the covector

The intermediate vector is chosen in the fixed hyperplane. The
ambient transformations used for both moves therefore preserve
the covector, including its normalization.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Index.Linear
open Module
universe u v w
open Recognition Isometry Submodule
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V] [Finite V]
  {f : Dual K V} {u : V}
variable {g r : Special K V}

def Fixes (f : Dual K V) (g : Special K V) : Prop := ∀ x, f (g.val x) = f x

omit [Finite V] in
theorem Fixes.mul (a : Fixes f g) (b : Fixes f r) : Fixes f (g*r) :=
  fun x => (a _).trans (b x)

omit [Finite V] in
def Fixes.onKernel (a : Fixes f g) : LinearMap.ker f ≃ LinearMap.ker f :=
  Equiv.subtypeEquiv g.val.toEquiv fun x => by
    change f x = 0 ↔ f (g.val x) = 0
    rw [a x]

variable [Finite K] (hi : 2 < finrank K V)

theorem Fixes.commute (a : Fixes f g) (v : LinearMap.ker f) :
    g * step hi v = step hi (a.onKernel v) * g := by
  apply Subtype.ext
  apply LinearEquiv.ext
  intro x
  change g.val ((step hi v).val x) = (step hi (a.onKernel v)).val (g.val x)
  rw [step_apply,step_apply,map_add,map_smul,a]
  rfl

variable {X : Type w} (ρ : Special K V →* Equiv.Perm X)

theorem Fixes.equivariant (a : Fixes f g) (v : LinearMap.ker f) (x : X) :
    ρ g (ρ (step hi v) x) = ρ (step hi (a.onKernel v)) (ρ g x) := by
  have t := congrArg ρ (a.commute hi v)
  rw [map_mul,map_mul] at t
  exact DFunLike.congr_fun t x

include hi

theorem move_in {U : Submodule K V} (d : finrank K U + 2 < finrank K V)
    {x y : LinearMap.ker f} (a : x.val ∉ U) (b : y.val ∉ U) :
    ∃ g : Special K V, Fixes f g ∧ (∀ v ∈ U, g.val v = v) ∧ g.val x.val = y.val := by
  letI : FiniteDimensional K V := Module.Finite.of_finite
  obtain ⟨p,hp⟩ := CharP.exists K
  letI := hp
  letI := Fintype.ofFinite K
  obtain ⟨_,prime,_⟩ := FiniteField.card K p
  letI : Fact p.Prime := ⟨prime⟩
  by_cases m : y.val ∈ U ⊔ K ∙ x.val
  · have le : U ⊔ plane K x.val y.val ≤ U ⊔ K ∙ x.val :=
      sup_le le_sup_left (sup_le le_sup_right ((span_singleton_le_iff_mem _ _).mpr m))
    obtain ⟨z,hz,nz⟩ := room (f := f) (U := U ⊔ K ∙ x.val) (by
      have bound := grow U x.val
      have e := kernel_size f
      omega)
    obtain ⟨g,t,s,l⟩ := match_at p hi a b (show z ∉ U ⊔ plane K x.val y.val from fun h => nz (le h))
    exact ⟨g,l f ((LinearMap.mem_ker.mp x.property).trans (LinearMap.mem_ker.mp hz).symm)
      ((LinearMap.mem_ker.mp y.property).trans (LinearMap.mem_ker.mp hz).symm),t,s⟩
  obtain ⟨g,t,s,l⟩ := shear_step p hi a m
  exact ⟨g,l f ((LinearMap.mem_ker.mp x.property).trans (LinearMap.mem_ker.mp y.property).symm),t,s⟩

theorem transitive {x y : LinearMap.ker f} (a : x ≠ 0) (b : y ≠ 0) :
    ∃ g : Special K V, Fixes f g ∧ g.val x.val = y.val := by
  obtain ⟨g,h,_,e⟩ := move_in hi (U := ⊥) (x := x) (y := y) (by rw [finrank_bot]; omega)
    (fun t => a (Subtype.ext (Submodule.mem_bot K |>.mp t)))
    (fun t => b (Subtype.ext (Submodule.mem_bot K |>.mp t)))
  exact ⟨g,h,e⟩

theorem degree [Finite X] (faith : ρ.ker ≤ Subgroup.center (Special K V)) (nf : f ≠ 0) :
    Nat.card K ^ (finrank K V - 1) ≤ Nat.card X := by
  letI := action hi ρ f
  letI : FiniteDimensional K (LinearMap.ker f) := Module.Finite.of_finite
  have lo := kernel_size f
  letI : Nontrivial (LinearMap.ker f) := finrank_pos_iff.mp (by omega : 0 < finrank K (LinearMap.ker f))
  obtain ⟨u,nu⟩ := exists_ne (0 : LinearMap.ker f)
  obtain ⟨x,m⟩ := visible hi ρ faith nf nu
  have t : Nat.card (LinearMap.ker f) ≤ Nat.card X := by
    apply support_bound (u := u) (x := x) m
    intro v nv
    obtain ⟨g,p,e⟩ := transitive hi nu nv
    have h : p.onKernel u = v := Subtype.ext e
    refine ⟨ρ g,fun y => ?_⟩
    exact h ▸ p.equivariant hi ρ u y
  rw [Module.natCard_eq_pow_finrank (K := K)] at t
  exact (Nat.pow_le_pow_right Nat.card_pos lo).trans t

end QIso.Supplement.Index.Linear
