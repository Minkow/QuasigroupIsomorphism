import Supplement.Nonalternating

/-!
# The primitive representation law given the small-index bound

The exponent is 40 throughout. The preliminary group-theoretic bound
is formulated on the acting subgroup of the additive automorphism group.
The classification input is applied only to a dense faithful simple
module of large order outside the alternating and linear cases.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement
open Module Subgroup Moving Clifford Tensor Tensor.Problem Tensor.Problem.NaturalAction
universe u v w

def SmallIndexBound (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (V : Type v) [AddCommGroup V] [Module (ZMod p) V] [Finite V] [Nontrivial V]
    (P : Subgroup (AddAut V)), (motion P.subtype ⊤).Irreducible →
    (motion P.subtype ⊤).Primitive → Nat.card V ^ 40 < Nat.card P →
    ∃ R : Subgroup P, R.Normal ∧ Quasi R ∧ R.index ≤ Nat.card V ^ 5

variable {p : ℕ} [Fact p.Prime] {Q : Problem.{u,v,w} p}
  {N : Subgroup Q.Marginal}

theorem natural_copy {K W : Type v} [Field K] [Finite K] [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    {T : Subgroup (W ≃ₗ[K] W)} (n : Natural T) (φ : N →* T) (onto : Function.Surjective φ) :
    LinearCopy (additive (T.subtype.comp φ)) ∨ FormCopy (additive (T.subtype.comp φ)) := by
  rcases n with lin | ⟨O,eq⟩
  · left
    refine ⟨K,inferInstance,inferInstance,fun g a x => map_smul (φ g).val a x,?_⟩
    intro f det
    let e := f.equivOfDetNeZero (det ▸ one_ne_zero)
    have mem : e ∈ T := by
      rw [lin,MonoidHom.mem_ker]
      apply Units.ext
      rw [LinearEquiv.coe_det]
      exact det
    obtain ⟨g,h⟩ := onto ⟨e,mem⟩
    exact ⟨g,fun x => (DFunLike.congr_fun (congrArg Subtype.val h) x).symm⟩
  right
  have s (g : N) : (φ g).val ∈ Embedded.isometries O := by
    apply commutator_le_self
    rw [←eq]
    exact (φ g).property
  refine ⟨K,inferInstance,inferInstance,inferInstance,O.B,O.q,
    fun g a x => map_smul (φ g).val a x,fun g => (s g).1,fun g => (s g).2,?_,?_⟩
  · cases m : O.marked with
    | false => exact Or.inl (O.plain m).1
    | true => exact Or.inr (O.extra m).2
  intro f g hf hg
  have mem : ⁅f,g⁆ ∈ T := by rw [eq]; exact commutator_mem_commutator hf hg
  obtain ⟨r,h⟩ := onto ⟨⁅f,g⁆,mem⟩
  exact ⟨r,fun x => DFunLike.congr_fun (congrArg Subtype.val h) x⟩

theorem constituent_of (E : Embedded N) {D : Type v} [Field D] [Finite D] [CharP D p]
    [Module D E.U] (q : Quasi N) (mono : Function.Injective E.act)
    (lin : ∀ g (c : D) x, E.act g (c • x) = c • E.act g x) (d : Dense E.act D)
    (dim : 35 < finrank D E.U)
    (choice : PermutationConstituent D E.act ∨ ExtendedNatural p D E.act lin) :
    Constituent N := by
  rcases choice with ⟨I,_,σ,U,π,s⟩ | h
  · obtain ⟨F,m⟩ := s.model q mono d dim
    exact ⟨E.U,E.add,E.module,E.nz,E.act,E.inc,E.inj,E.eqn,
      Or.inr (Or.inr (Deletion.alt_copy m d))⟩
  obtain ⟨K,W,_,_,_,_,_,_,T,φ,e,n,_,onto,hit⟩ :=
    h.descend q d dim
  letI : Finite W := Finite.of_injective e e.injective
  letI : FiniteDimensional K W := Module.Finite.of_finite
  letI : Module (ZMod p) W := SmallIndex.prime p K W
  refine ⟨W,inferInstance,inferInstance,inferInstance,additive (T.subtype.comp φ),
    E.inc.comp e.toAddMonoidHom,E.inj.comp e.injective,?_,?_⟩
  · exact fun g x => (congrArg E.inc (hit g x)).trans (E.eqn g _)
  exact (natural_copy n φ onto).imp_right Or.inl

theorem constituent (classify : RepresentationInput.{v} p)
    (pos : 0 < Q.a) (irr : Q.Irreducible) (prim : Primitive Q)
    (big : p^(40*Q.a) < Q.imageSize) (A : Q.Anchor) : Constituent A.R := by
  letI := A.normal
  obtain ⟨E,D,_,_,lin,d⟩ := simple_copy pos A.R
  letI := E.finite_field D
  letI := E.char_field D
  have mono := E.faithful irr prim
  have dim := high_degree A big E mono lin
  have order : Nat.card E.U ^ 19 < Nat.card A.R :=
    (Nat.pow_le_pow_right Nat.card_pos (by decide : 19 ≤ 35)).trans_lt (large_copy A big E)
  exact constituent_of E A.quasi mono lin d dim
    (large_alternatives classify A.quasi mono lin d dim order)

theorem primitive_of_index (p : ℕ) [Fact p.Prime]
    (index : SmallIndexBound.{v} p) (classify : RepresentationInput.{v} p) :
    PrimitiveLaw.{u,v,w} p 40 := by
  intro Q pos irr prim big
  letI : Nontrivial Q.X := finrank_pos_iff.mp pos
  have card (k : ℕ) : Nat.card Q.X ^ k = p^(k*Q.a) := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod p),Nat.card_eq_fintype_card,ZMod.card,
      ←pow_mul,mul_comm]
  obtain ⟨N,n,q,h⟩ := index Q.X Q.Marginal (marginal_irr irr) (marginal_prim prim)
    (by rw [card]; exact big)
  rw [card] at h
  let A : Q.Anchor := ⟨N,n,q,h⟩
  exact ⟨A,constituent classify pos irr prim big A⟩

end QIso.Supplement
