import Quasigroup.CliffordBasis

/-!
# A finite double-centralizer argument

Project the space of all tuples onto the cyclic submodule generated
by the identity tuple. Every matrix entry of this projection commutes
with an endomorphism that centralizes the commutant. Thus the latter
endomorphism is already a scalar from the acting ring.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement
open Module
universe u v t

section
variable {R : Type u} [Ring R] {V : Type v} [AddCommGroup V] [Module R V]

theorem commute_tuple {I : Type t} [Fintype I] (f : V →+ V)
    (comm : ∀ (a : End R V) x, f (a x) = a (f x))
    (h : (I → V) →ₗ[R] V) (x : I → V) : h (fun i => f (x i)) = f (h x) := by
  have d (y : I → V) : h y = ∑ i : I, h (Pi.single i (y i)) := by
    rw [←map_sum,Finset.univ_sum_single]
  rw [d,d x,map_sum]
  exact Finset.sum_congr rfl fun i _ =>
    (comm (h.comp (LinearMap.single R (fun _ : I => V) i)) (x i)).symm

theorem finite_density (R : Type u) [Ring R] [Module R V] [IsSemisimpleModule R V]
    [Finite V] (f : V →+ V) (comm : ∀ (a : End R V) x, f (a x) = a (f x)) :
    ∃ r : R, ∀ x, r • x = f x := by
  letI := Fintype.ofFinite V
  let x := fun v : V => v
  let L := Submodule.span R {x}
  obtain ⟨M,h⟩ := exists_isCompl L
  let P := L.linearProjOfIsCompl M h
  have e : (P x).val = x :=
    congrArg Subtype.val (Submodule.linearProjOfIsCompl_apply_left h
      (⟨x,Submodule.subset_span (Set.mem_singleton _)⟩ : L))
  have eq : (P (fun i => f (x i))).val = fun i => f (x i) := by
    funext i
    have w := commute_tuple f comm ((LinearMap.proj i).comp (L.subtype.comp P)) x
    change (P (fun j => f (x j))).val i = f ((P x).val i) at w
    rwa [e] at w
  have mem : (fun i => f (x i)) ∈ L := eq ▸ (P (fun i => f (x i))).property
  obtain ⟨r,hr⟩ := Submodule.mem_span_singleton.mp mem
  exact ⟨r,congrFun hr⟩

def schurField (R : Type u) [Ring R] (V : Type v) [AddCommGroup V] [Module R V]
    [IsSimpleModule R V] [Finite V] : Field (End R V) := by
  letI : Finite (End R V) := Finite.of_injective (fun f : End R V => fun x => f x)
    (fun f g h => LinearMap.ext (congrFun h))
  exact littleWedderburn (End R V)

end

variable {G : Type u} [Group G] {V : Type v} [AddCommGroup V]
  {K : Type t} [Field K] [Module K V]

def operatorRing (ρ : G →* AddAut V) : Subring (AddMonoid.End V) :=
  Subring.closure (Set.range (fun g => (ρ g).toAddMonoidHom))

/-- Equality with the full endomorphism ring in the direction needed
for arbitrary changes of scalars. The reverse inclusion follows from
linearity of the operators. -/
def Dense (ρ : G →* AddAut V) (K : Type t) [Field K] [Module K V] : Prop :=
  ∀ f : End K V, f.toAddMonoidHom ∈ operatorRing ρ

end QIso.Supplement
