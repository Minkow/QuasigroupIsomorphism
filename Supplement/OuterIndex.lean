import Supplement.AbelianWidth
import Supplement.ProjectiveLines

/-!
# A small transitive degree for a projective section

Only the inequality for outer automorphisms is an external input here.
A proper subgroup of the simple section is constructed by projecting
an ordinary point stabilizer, using a point whose line is moved.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement
open Subgroup Diagonal
universe v

/-- The finite simple group input corresponding to Jaikin-Zapirain and
Pyber, Lemma 2.6, in the form for a proper subgroup. -/
def OuterIndexInput : Prop :=
  ∀ (G : Type v) [Group G] [Finite G] [IsSimpleGroup G], Nonabelian G →
    ∀ L : Subgroup G, L ≠ ⊤ → (MulAut.conj (G := G)).range.index ≤ L.index

theorem OuterIndexInput.order (outer : OuterIndexInput.{v})
    {G : Type v} [Group G] [Finite G] [IsSimpleGroup G] (na : Nonabelian G)
    {L : Subgroup G} (proper : L ≠ ⊤) :
    Nat.card (MulAut G) ≤ Nat.card G * L.index := by
  have c := Nat.card_le_card_of_surjective _ (MulAut.conj (G := G)).rangeRestrict_surjective
  have h := Nat.mul_le_mul (outer G na L proper) c
  rwa [index_mul_card,mul_comm L.index] at h

namespace Matrix.Frame.Projection
variable {K V F : Type v} [Field K] [AddCommGroup V] [Module K V] [Group F]
  {P : Subgroup (AddAut V)} {A : Frame P K} {f : P →* F}
  (B : Projection A f) {S : Subgroup F}

include B
theorem nonscalar (nz : S ≠ ⊥) : ¬ S.comap f ≤ A.Z := by
  intro h
  rw [←B.kernel,←Subgroup.map_eq_bot_iff,map_comap_eq_self_of_surjective B.onto] at h
  exact nz h

theorem moved (nz : S ≠ ⊥) (sub : S.comap f ≤ A.H) :
    ∃ (x : S.comap f) (v : V), ∀ c : K, x.val.val v ≠ c • v := by
  by_contra! h
  apply B.nonscalar nz
  intro g hg
  obtain ⟨c,m⟩ := scalar_of_lines K g.val.toAddMonoidHom (A.linear (sub hg)) (h ⟨g,hg⟩)
  exact A.in_Z (sub hg) (c := c) m

variable [Finite V]

theorem proper_subgroup (nz : S ≠ ⊥) (sub : S.comap f ≤ A.H) :
    ∃ L : Subgroup S, L ≠ ⊤ ∧ L.index ≤ Nat.card V := by
  obtain ⟨x,v,d⟩ := B.moved nz sub
  let T : Subgroup (S.comap f) := {
    carrier := {g | g.val.val v = v}
    one_mem' := rfl
    mul_mem' := by
      intro a b ha hb
      change a.val.val (b.val.val v) = v
      rw [show b.val.val v = v from hb]
      exact ha
    inv_mem' := by
      intro a ha
      exact a.val.val.symm_apply_eq.mpr (Eq.symm ha) }
  let π := f.subgroupComap S
  refine ⟨T.map π,?_,?_⟩
  · intro h
    obtain ⟨y,hy,eq⟩ := mem_map.mp (show π x ∈ T.map π by rw [h]; trivial)
    have t : f (x.val * y.val⁻¹) = 1 := by
      rw [map_mul,map_inv,show f y.val = f x.val from congrArg Subtype.val eq,mul_inv_cancel]
    obtain ⟨c,hc⟩ := A.scalar_of_Z (B.in_scalars t)
    apply d c
    have z := hc (y.val.val v)
    change x.val.val (y.val.val.symm (y.val.val v)) = c • y.val.val v at z
    rwa [y.val.val.symm_apply_apply,show y.val.val v = v from hy] at z
  have t : (T.map π).index ≤ T.index :=
    Nat.le_of_dvd (Nat.pos_of_ne_zero index_ne_zero_of_finite) (T.index_map_dvd (B.surj S))
  apply t.trans
  letI : Nonempty T := ⟨1⟩
  apply Nat.le_of_mul_le_mul_right _ (show 0 < Nat.card T from Nat.card_pos)
  rw [index_mul_card]
  apply Index.label_count T id Function.injective_id (fun x => x.val.val v)
  intro g h eq
  exact h.val.val.symm_apply_eq.mpr eq

theorem simple_cost [Finite F] [Nontrivial V] [IsSimpleGroup S]
    (outer : OuterIndexInput.{v}) (nz : S ≠ ⊥) (n : S.Normal)
    (sub : S.comap f ≤ A.H) (na : Nonabelian S) :
    Nat.card A.H ≤ Nat.card S * Nat.card V * Nat.card (cut A.H (S.comap f)) := by
  obtain ⟨L,proper,t⟩ := B.proper_subgroup nz sub
  exact (B.perfect_cut n sub le_rfl (perfect na)).trans
    (Nat.mul_le_mul_right _ ((outer.order na proper).trans (Nat.mul_le_mul_left _ t)))

end Matrix.Frame.Projection
end QIso.Supplement
