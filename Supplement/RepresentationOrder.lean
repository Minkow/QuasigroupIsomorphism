import Supplement.Nonalternating
import Supplement.Orders.SmallLinear

/-!
# A numerical form of the remaining representation hypothesis

In the presence of density, the extension-field comparison itself
forces a large classical central quotient. Outside the families
already handled, its only remaining content is an upper bound
on the order of the acting group.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement
open Module Subgroup Moving
universe v

variable {G D V : Type v} [Group G] [Field D] [AddCommGroup V] [Module D V]
  {ρ : G →* AddAut V} {p : ℕ}

theorem ExtendedNatural.classical_quotient
    {lin : ∀ g (c : D) x, ρ g (c • x) = c • ρ g x}
    (h : ExtendedNatural p D ρ lin) (q : Quasi G) (mono : Function.Injective ρ)
    (d : Dense ρ D) (dim : 35 < finrank D V) : LargeClassical (G ⧸ center G) := by
  obtain ⟨K,W,_,_,_,_,_,_,T,⟨J,kind,same⟩,C,Z,_,_,_,_,_,A,B,e⟩ := h
  let α := A.extended ρ lin
  let β := B.extended (additive T.subtype) (fun g c x => map_smul g.val c x)
  have a : A.Extends ρ α := A.element_incl _ _
  have b : B.Extends (additive T.subtype) β := B.element_incl _ _
  have hi : 35 < finrank K W := by rw [B.dimension,←A.dimension]; exact dim
  have real : Classical K W J := by
    rcases kind with r|⟨O,k⟩
    · exact r
    have sub : α.range ≤ β.range :=
      (perfect_range α q.perfect).symm.le.trans
        ((derived_inclusion e).trans (commutator_le_self _))
    have t : T ≤ quadraticGroup K O.q := by rw [same,k]; exact commutator_le_self _
    exact (O.reducible (by omega) t (extension_irreducible a b d sub)).elim
  have perf := (real.natural (by omega)).perfect (by omega)
  rw [←same] at perf
  obtain ⟨f,t,k⟩ := compare_images α β q.perfect perf e (extension_injective b)
  have i : Function.Injective f := by
    intro g h eq
    have m : α g = α h := by rw [←k,←k,eq]
    apply mono
    exact AddEquiv.ext (fun x => A.injective ((a g x).symm.trans
      ((DFunLike.congr_fun m _).trans (a h x))))
  have eq : Nonempty (G ≃* Derived J) := by
    unfold Derived
    rw [←same]
    exact ⟨MulEquiv.ofBijective f ⟨i,t⟩⟩
  obtain ⟨r⟩ := eq
  exact ⟨K,W,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    J,real,hi,⟨centralQuotient r⟩⟩

def LinearOrderInput (p : ℕ) : Prop :=
  ∀ (G D V : Type v) [Group G] [Finite G] [Field D] [Finite D] [CharP D p]
    [AddCommGroup V] [Module D V] [Finite V] [Nontrivial V] (ρ : G →* AddAut V),
    Quasi G → Function.Injective ρ → (∀ g (c : D) x, ρ g (c • x) = c • ρ g x) →
    Dense ρ D → 35 < finrank D V → (∀ l, ¬ Factors.Alternating (G ⧸ center G) l) →
    ¬ SLImage (G ⧸ center G) → ¬ LargeClassical (G ⧸ center G) →
    ¬ OrderTest (G ⧸ center G) →
    Nat.card G ≤ Nat.card V ^ 19

theorem RepresentationInput.bound (h : RepresentationInput.{v} p) : LinearOrderInput.{v} p := by
  intro G D V _ _ _ _ _ _ _ _ _ ρ q inj lin d dim alt sl cl _
  by_contra! big
  exact cl ((h G D V ρ q inj lin d dim big alt (fun l => sl l.unrestricted) cl).classical_quotient q inj d dim)

theorem LinearOrderInput.full (h : LinearOrderInput.{v} p) : RepresentationInput.{v} p := by
  intro G D V _ _ _ _ _ _ _ _ _ ρ q inj lin d dim big alt sl cl
  have fail : ¬ OrderTest (G ⧸ center G) :=
    fun t => big.not_ge (t.bound inj lin d dim)
  have other : ¬ SLImage (G ⧸ center G) := by
    letI := q.simple
    exact fun a => a.split.elim sl fail
  exact (big.not_ge (h G D V ρ q inj lin d dim alt other cl fail)).elim

theorem order_iff_representation (p : ℕ) : LinearOrderInput.{v} p ↔ RepresentationInput.{v} p :=
  ⟨LinearOrderInput.full,RepresentationInput.bound⟩

end QIso.Supplement
