import Quasigroup.BlockRead

/-!
# Reduction of a transitive elementary abelian layer to one linear group

We keep the linear estimate as a parameter. It is required only for
joint quotients of a subgroup of the automorphism group of a finite
elementary abelian group.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
open Subgroup Equiv
namespace QIso.Overlap
universe u v w t
variable {I : Type u} {T : I → Type v} [∀ i, Group (T i)]
    {G : Type w} [Group G] {S : Finset I} {f : ∀ i, G →* T i}

theorem Joint.descend {H : Type*} [Group H] (h : Joint S f)
    (φ : G →* H) (le : ∀ i ∈ S, φ.ker ≤ (f i).ker) :
    ∃ d : ∀ i, φ.range →* T i, Joint S d := by
  have factor (i : I) : ∃ d : φ.range →* T i, i ∈ S → ∀ g, d (φ.rangeRestrict g) = f i g := by
    by_cases hi : i ∈ S
    · let e := QuotientGroup.quotientKerEquivRange φ
      refine ⟨(QuotientGroup.lift φ.ker (f i) (le i hi)).comp e.symm.toMonoidHom,?_⟩
      intro _ g
      change QuotientGroup.lift φ.ker (f i) (le i hi) (e.symm (e (QuotientGroup.mk g))) = _
      rw [MulEquiv.symm_apply_apply]
      rfl
    · exact ⟨1,fun h => (hi h).elim⟩
  choose d hd using factor
  refine ⟨d,?_⟩
  intro z
  obtain ⟨g,hg⟩ := h z
  exact ⟨φ.rangeRestrict g,fun i hi => (hd i hi g).trans (hg _ hi)⟩

variable [∀ i, Nontrivial (T i)] {α : Type t} {ρ : G →* Perm α} {M : Subgroup G}
    {p : ℕ} {c : ℝ}

/-- Explicit external input for the linear part of Lemma 8.2.
Multiplicative notation is used for the elementary abelian group. -/
def LinearEstimate (T : I → Type v) [∀ i, Group (T i)] [∀ i, Nontrivial (T i)]
    (c : ℝ) : Prop :=
  ∀ (E : Type t) [Group E] [Finite E] (p : ℕ), p.Prime →
    (∀ x y : E, x*y = y*x) → (∀ x : E, x^p = 1) →
    ∀ (H : Subgroup (MulAut E)) (S : Finset I) (f : ∀ i, H →* T i),
      Joint S f → indexSum T S ≤ c*Real.logb 2 (Nat.card E)

theorem comm_ext (h : Transitive ρ M) {g k : Perm α}
    (hg : ∀ y ∈ M, g * ρ y = ρ y * g) (hk : ∀ y ∈ M, k * ρ y = ρ y * k)
    (a : α) (e : g a = k a) : g = k := by
  apply Perm.ext
  intro b
  obtain ⟨y,hy,rfl⟩ := h a b
  rw [← Perm.mul_apply,hg _ hy,Perm.mul_apply,e,← Perm.mul_apply,← hk _ hy,Perm.mul_apply]

namespace ElementaryImage
variable (u : ElementaryImage ρ M p)

abbrev Realized (ρ : G →* Perm α) (M : Subgroup G) := M.map ρ.rangeRestrict

include u
theorem abelian (x y : Realized ρ M) : x*y = y*x := by
  obtain ⟨a,ha,e⟩ := mem_map.mp x.property
  obtain ⟨b,hb,e'⟩ := mem_map.mp y.property
  apply Subtype.ext
  change x.val*y.val = y.val*x.val
  rw [← e,← e']
  exact Subtype.ext (u.comm _ ha _ hb)

theorem exponent (x : Realized ρ M) : x^p = 1 := by
  obtain ⟨a,ha,e⟩ := mem_map.mp x.property
  apply Subtype.ext
  change x.val^p = 1
  rw [← e]
  exact Subtype.ext (u.power _ ha)

theorem regular [Finite α] [Nonempty α] (h : Transitive ρ M) :
    Nat.card ↥(Realized ρ M) = Nat.card α := by
  let a := Classical.arbitrary α
  let eval (x : Realized ρ M) := x.val.val a
  have commute (x : Realized ρ M) (y : G) (hy : y ∈ M) :
      x.val.val*ρ y = ρ y*x.val.val := by
    obtain ⟨g,hg,e⟩ := mem_map.mp x.property
    rw [← e]
    exact u.comm _ hg _ hy
  have bij : Function.Bijective eval := by
    constructor
    · intro x y e
      exact Subtype.ext (Subtype.ext (comm_ext h (commute x) (commute y) a e))
    · intro b
      obtain ⟨g,hg,e⟩ := h a b
      exact ⟨⟨ρ.rangeRestrict g,⟨g,hg,rfl⟩⟩,e⟩
  exact Nat.card_congr (Equiv.ofBijective eval bij)

variable [M.Normal]

theorem linearize [Nonempty α] (h : Transitive ρ M) :
    ∃ φ : G →* MulAut ↥(Realized ρ M), ∀ g ∈ φ.ker, ∃ m ∈ M, ρ g = ρ m := by
  let E := Realized ρ M
  letI : E.Normal := (inferInstance : M.Normal).map ρ.rangeRestrict ρ.rangeRestrict_surjective
  let φ : G →* MulAut ↥E := MulAut.conjNormal.comp ρ.rangeRestrict
  refine ⟨φ,?_⟩
  intro g hg
  have hcomm (y : G) (hy : y ∈ M) : ρ g * ρ y = ρ y * ρ g := by
    let t : E := ⟨ρ.rangeRestrict y,⟨y,hy,rfl⟩⟩
    have he : φ g t = t := by rw [MonoidHom.mem_ker.mp hg,MulAut.one_apply]
    have e := MulAut.conjNormal_apply (ρ.rangeRestrict g) t
    change (φ g t).val = _ at e
    rw [he] at e
    exact congrArg Subtype.val (mul_inv_eq_iff_eq_mul.mp e.symm)
  let a := Classical.arbitrary α
  obtain ⟨m,hm,e⟩ := h a (ρ g a)
  exact ⟨m,hm,comm_ext h hcomm (u.comm _ hm) a e.symm⟩

theorem charge [Finite α] [Nonempty α] (linear : LinearEstimate.{u,v,t} T c)
    (h : Transitive ρ M) (joint : Joint S f)
    (zero : ∀ i ∈ S, M ≤ (f i).ker) (acts : ∀ i ∈ S, ρ.ker ≤ (f i).ker) :
    indexSum T S ≤ c*Real.logb 2 (Nat.card α) := by
  obtain ⟨φ,hφ⟩ := u.linearize h
  have le (i : I) (hi : i ∈ S) : φ.ker ≤ (f i).ker := by
    intro g hg
    obtain ⟨m,hm,e⟩ := hφ g hg
    exact MonoidHom.mem_ker.mpr ((Diagonal.forced_value (acts i hi) e).trans
      (MonoidHom.mem_ker.mp (zero i hi hm)))
  obtain ⟨F,hF⟩ := joint.descend φ le
  have he := linear _ _ u.prime u.abelian u.exponent φ.range S F hF
  rwa [u.regular h] at he

end ElementaryImage
end QIso.Overlap
