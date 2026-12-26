import Supplement.Primitive.Coatom

/-!
# The component degree

The one-factor case needs equality of the two degrees. Otherwise
a small component degree could enter the wrong numerical estimate.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Primitive
open Subgroup Equiv Diagonal Factors Overlap
universe u v
variable {G T : Type u} [Group G] [Group T] {n r : ℕ}
open MulAction Soluble
variable {X : Type u} [MulAction G X] {M : Subgroup G} [M.Normal]
variable {q : M →* T} {x : X}
namespace Rows
variable (D : Rows q x)

theorem single (one : D.r = 1) : D.shuffle.ker = ⊤ := by
  apply top_unique
  intro a _
  apply MonoidHom.mem_ker.mpr
  apply Equiv.ext
  intro i
  exact Fin.ext (by omega)

theorem same_degree [Nontrivial X] (prim : IsPreprimitive G X) (one : D.r = 1) (i : Fin D.r)
    {B : Subgroup (D.act i).range} (sub : preserves (D.act i).range (viewed q x) ≤ B)
    (max : IsCoatom B) : B.index = Nat.card X := by
  let k : G →* D.shuffle.ker :=
    (MonoidHom.id G).codRestrict _ (fun a => (D.single one).ge (mem_top a))
  let p := (D.act i).rangeRestrict.comp k
  have onto : Function.Surjective p :=
    (D.act i).rangeRestrict_surjective.comp (fun a => ⟨a.val,Subtype.ext rfl⟩)
  have v : stabilizer G x ≤ B.comap p := by
    intro a t
    exact sub (D.local_preserves i (k a) t)
  have u : stabilizer G x = B.comap p := by
    rcases v.eq_or_lt with e|e
    · exact e
    have t := ((isCoatom_stabilizer_iff_preprimitive G x).mpr prim).2 _ e
    exact (max.1 (top_unique (fun a _ => by
      obtain ⟨a,rfl⟩ := onto a
      exact show a ∈ B.comap p from t.ge (mem_top a)))).elim
  rw [←B.index_comap_of_surjective onto,←u,index_stabilizer,orbit_eq_univ,Set.ncard_univ]

theorem component [IsPretransitive M X] [Nontrivial X] [Finite T] [IsSimpleGroup T]
    (prim : IsPreprimitive G X) (k : Nat.card X < Nat.card M)
    (small : viewed q x ≠ ⊤) (i : Fin D.r) :
    ∃ B : Subgroup (D.act i).range, IsCoatom B ∧ ¬ (inside (D.inner_mem i)).range ≤ B ∧
      B.index ^ D.r ≤ Nat.card X ∧ (D.r = 1 → B.index = Nat.card X) := by
  have d := proper (D.inner_mem i) (D.nontrivial_image k) small
  obtain ⟨B,p,t⟩ := maximal _ d
  have s : ∀ a : (D.act i).range, ∃ b : T, ∃ g ∈ B, a = inside (D.inner_mem i) b * g := by
    intro a
    obtain ⟨b,g,v,e⟩ := D.local_decompose i a
    exact ⟨b,g,p v,e⟩
  have m : ¬ (inside (D.inner_mem i)).range ≤ B := by
    intro l
    apply t.1
    apply top_unique
    intro a _
    obtain ⟨b,g,v,rfl⟩ := s a
    exact B.mul_mem (l ⟨b,rfl⟩) v
  have e : B.index ≤ (viewed q x).index := coset_limit _ ((contains _).trans (comap_mono p)) s
  exact ⟨B,t,m,(Nat.pow_le_pow_left e _).trans (D.bound.trans D.degree_eq.le),
    fun one => D.same_degree prim one i p t⟩

end Rows

end QIso.Supplement.Primitive
