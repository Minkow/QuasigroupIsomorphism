import Supplement.DeletedModel

/-!
# Prime-field descent of the deleted module

Apply the matrix-field quotient map only to prime-field coordinates.
Its image is nonzero and invariant. Density forces it to be the whole
simple copy. In particular no isomorphism between fields is required.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Deletion
open Module CyclicScan Tensor Tensor.Problem Tensor.Problem.NaturalAction
universe u v w t
variable {p : ℕ} [Fact p.Prime] {G : Type u} [Group G]
  {V : Type v} [AddCommGroup V] [Module (ZMod p) V]
  {K : Type w} [Field K] [CharP K p] [Module K V]
  {I : Type t} [Fintype I]

def lift (p : ℕ) [Fact p.Prime] (K : Type w) [Field K] [CharP K p] :
    Deleted.Space p I →+ Aug K I where
  toFun x := ⟨fun i => ZMod.castHom (dvd_refl p) K (x.val i),by
    apply LinearMap.mem_ker.mpr
    change ∑ i, ZMod.castHom (dvd_refl p) K (x.val i) = 0
    rw [← map_sum,show ∑ i, x.val i = 0 from LinearMap.mem_ker.mp x.property,map_zero]⟩
  map_zero' := Subtype.ext (funext fun _ => map_zero _)
  map_add' x y := Subtype.ext (funext fun i => map_add _ (x.val i) (y.val i))

variable {ρ : G →* AddAut V} {F : Aug K I →ₗ[K] V}

def prime (p : ℕ) [Fact p.Prime] [CharP K p] [Module (ZMod p) V]
    (F : Aug K I →ₗ[K] V) : Deleted.Space p I →ₗ[ZMod p] V :=
  (F.toAddMonoidHom.comp (lift p K)).toZModLinearMap p

theorem kernel (m : Model ρ F) (x : Deleted.Space p I) :
    prime p F x = 0 ↔ ∀ i j, x.val i = x.val j := by
  change F (lift p K x) = 0 ↔ _
  rw [m.ker]
  exact ⟨fun h i j => (ZMod.castHom (dvd_refl p) K).injective (h i j),
    fun h i j => congrArg (ZMod.castHom (dvd_refl p) K) (h i j)⟩

theorem induce {g : G} {σ : Equiv.Perm I} (h : Induces F (ρ g) σ)
    (x : Deleted.Space p I) :
    ∃ y : Deleted.Space p I, (∀ i, y.val (σ i) = x.val i) ∧ prime p F y = ρ g (prime p F x) := by
  let y : Deleted.Space p I :=
    ⟨fun i => x.val (σ.symm i),(σ.symm.sum_comp x.val).trans (LinearMap.mem_ker.mp x.property)⟩
  exact ⟨y,fun i => congrArg x.val (σ.symm_apply_apply i),h (lift p K x)⟩

theorem onto (m : Model ρ F) (d : Dense ρ K) : Function.Surjective (prime p F) := by
  let H := (prime p F).toAddMonoidHom.range
  have st (g : G) (x : V) (hx : x ∈ H) : ρ g x ∈ H := by
    obtain ⟨y,rfl⟩ := hx
    obtain ⟨σ,h⟩ := m.acts g
    obtain ⟨z,_,eq⟩ := induce h y
    exact ⟨z,eq⟩
  obtain ⟨i,j,k,a,b,c⟩ := three m.letters
  let x : Deleted.Space p I := diff (ZMod p) i j
  have nz : prime p F x ≠ 0 := by
    intro eq
    have same := (kernel m x).mp eq i k
    exact one_ne_zero ((diff_hit a).symm.trans (same.trans (diff_miss b c)))
  exact d.spans H st ⟨x,rfl⟩ nz

theorem alt_copy {Q : Problem.{u,v,w} p} {N : Subgroup Q.Marginal}
    {V : Type v} [AddCommGroup V] [Module (ZMod p) V]
    {K : Type v} [Field K] [CharP K p] [Module K V]
    {I : Type v} [Fintype I] {F : Aug K I →ₗ[K] V} {ρ : N →* AddAut V}
    (m : Model ρ F) (d : Dense ρ K) : AltCopy (Q := Q) ρ := by
  letI := DistribMulAction.compHom V ρ
  letI : Nonempty I := Fintype.card_pos_iff.mp (by have := m.letters; omega)
  refine ⟨I,inferInstance,inferInstance,prime p F,⟨onto m d,fun x => (kernel m x).mp,?_⟩,?_⟩
  · intro g _
    obtain ⟨σ,h⟩ := m.acts g
    exact ⟨σ,induce h⟩
  intro σ e
  obtain ⟨g,h⟩ := m.even σ e
  exact ⟨g,Subgroup.mem_top _,induce h⟩

end QIso.Supplement.Deletion
