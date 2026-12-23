import Supplement.Coordinates
import Quasigroup.HyperbolicNorm

/-!
# Matching the unitary row

The nonidentity involutions correspond under every field identification.
Successively splitting off vectors of norm one then matches the two forms.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Hermitian
open Module Subgroup Sesqui Polar
universe u v
variable {K V : Type u} [Field K] [AddCommGroup V] [Module K V]
  {L W : Type v} [Field L] [AddCommGroup W] [Module L W]

theorem unique_two {G : Type u} [Group G] [Finite G] [IsCyclic G] (g h : G)
    (ng : g ≠ 1) (nh : h ≠ 1) (gg : g * g = 1) (hh : h * h = 1) : g = h := by
  letI := Fintype.ofFinite G
  by_contra ne
  have sub : ({g,h,1} : Finset G) ⊆ Finset.univ.filter (fun x => x^2 = 1) := by
    intro x hx
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl|rfl|rfl <;> simp [sq,gg,hh]
  have t := (Finset.card_le_card sub).trans (IsCyclic.card_pow_eq_one_le (by decide : 0 < 2))
  simp [ne,ng,nh] at t

def asAlg (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) K] (σ : K ≃+* K) :
    K ≃ₐ[ZMod p] K where
  __ := σ
  commutes' x := by
    have h := ZMod.natCast_zmod_val x
    change σ (algebraMap (ZMod p) K x) = _
    rw [← h, map_natCast, map_natCast]

theorem involutions (p : ℕ) [Fact p.Prime] [CharP K p] [Finite K] (σ δ : K ≃+* K)
    (a : ∃ c, σ c ≠ c) (b : ∃ c, δ c ≠ c)
    (i : ∀ c, σ (σ c) = c) (j : ∀ c, δ (δ c) = c) : σ = δ := by
  letI := ZMod.algebra K p
  obtain ⟨x,hx⟩ := a
  obtain ⟨y,hy⟩ := b
  have eq := unique_two (asAlg p σ) (asAlg p δ)
    (fun h => hx (DFunLike.congr_fun h x)) (fun h => hy (DFunLike.congr_fun h y))
    (AlgEquiv.ext i) (AlgEquiv.ext j)
  exact RingEquiv.ext fun c => DFunLike.congr_fun eq c

theorem intertwine (p : ℕ) [Fact p.Prime] [CharP K p] [Finite K]
    (σ : K ≃+* K) (δ : L ≃+* L) (τ : K ≃+* L)
    (a : ∃ c, σ c ≠ c) (b : ∃ c, δ c ≠ c)
    (i : ∀ c, σ (σ c) = c) (j : ∀ c, δ (δ c) = c) (c : K) :
    δ (τ c) = τ (σ c) := by
  let r := (τ.trans δ).trans τ.symm
  have nz : ∃ x, r x ≠ x := by
    obtain ⟨y,hy⟩ := b
    refine ⟨τ.symm y,fun h => hy ?_⟩
    change τ.symm (δ (τ (τ.symm y))) = τ.symm y at h
    rw [τ.apply_symm_apply] at h
    exact τ.symm.injective h
  have inv (x : K) : r (r x) = x := by
    simp [r,j]
  have e := DFunLike.congr_fun (involutions p r σ nz a inv i) c
  change τ.symm (δ (τ c)) = σ c at e
  exact τ.symm_apply_eq.mp e

theorem norm_one [Nontrivial V] [Finite K] (B : Form K V) (nonid : ∃ c, B.σ c ≠ c)
    (h : B.ε = 1) : ∃ x, B x x = 1 := by
  have nz : ∃ x, B x x ≠ 0 := by
    by_contra! alt
    have f (c : K) : B.σ c = -c := by
      obtain ⟨x,y,rfl⟩ := Symmetry.every B c
      have t := B.skew alt x y
      rwa [B.swap x y,h,one_mul] at t
    obtain ⟨c,hc⟩ := nonid
    have one : (1 : K) = -1 := by simpa using f 1
    apply hc
    rw [f,← neg_one_mul,← one,one_mul]
  obtain ⟨x,hx⟩ := nz
  have fixed : B.σ (B x x) = B x x := by
    simpa [h] using (B.swap x x).symm
  have t : Hyperbolic.Twisted (Symmetry.structureOf B) := nonid
  obtain ⟨a,_,ha⟩ := Hyperbolic.norm_onto t (inv_ne_zero hx) (by
    change B.σ (B x x)⁻¹ = _
    rw [map_inv₀,fixed])
  change a * B.σ a = (B x x)⁻¹ at ha
  refine ⟨a • x,?_⟩
  rw [B.scale_left,B.scale,←mul_assoc,mul_comm (B.σ a),ha,inv_mul_cancel₀ hx]

def unitPart (B : Form K V) (x : V) (hx : B x x = 1) :
    Part B (fun a b : K => B.σ a * b) where
  put := LinearMap.toSpanSingleton K V x
  read := B.right x
  back a := by
    change B x (a • x) = a
    rw [B.scale,hx,mul_one]
  equation a y := B.scale_left a x y
  regular b h := by simpa using h 1

variable {B : Form K V} {E : Form L W}
  (P : Part B (fun a b : K => B.σ a * b)) (R : Part E (fun a b : L => E.σ a * b))

def join (F : Coordinates K P.rest L R.rest) : Coordinates K V L W where
  field := F.field
  e := (P.split.symm.toAddEquiv.trans
    (F.field.toAddEquiv.prodCongr F.e)).trans R.split.toAddEquiv
  scale k x := by
    obtain ⟨⟨a,u⟩,rfl⟩ := P.split.surjective x
    change R.split ((F.field.toAddEquiv.prodCongr F.e)
      (P.split.symm (k • P.split (a,u)))) =
      F.field k • R.split ((F.field.toAddEquiv.prodCongr F.e) (P.split.symm (P.split (a,u))))
    rw [map_smul,P.split.symm_apply_apply,←map_smul]
    exact congrArg R.split (Prod.ext (map_mul F.field k a) (F.scale k u))

theorem value (F : Coordinates K P.rest L R.rest) (a : K) (x : P.rest) :
    (join P R F).e (P.split (a,x)) = R.split (F.field a,F.e x) := by
  change R.split ((F.field.toAddEquiv.prodCongr F.e) (P.split.symm (P.split (a,x)))) = _
  rw [P.split.symm_apply_apply]
  rfl

theorem coordinates (p : ℕ) [Fact p.Prime] [CharP K p]
    [Finite K] [Finite L] [Finite V] [Finite W] (B : Form K V) (E : Form L W)
    (bn : ∃ c, B.σ c ≠ c) (en : ∃ c, E.σ c ≠ c)
    (bi : ∀ c, B.σ (B.σ c) = c) (ei : ∀ c, E.σ (E.σ c) = c)
    (bh : B.ε = 1) (eh : E.ε = 1)
    (τ : K ≃+* L) (eq : finrank K V = finrank L W) :
    ∃ F : Coordinates K V L W, ∀ x y, E (F.e x) (F.e y) = F.field (B x y) := by
  generalize bound : finrank K V = n at *
  rw [← bound] at eq
  induction n using Nat.strong_induction_on generalizing V W with
  | h n ih =>
    letI : FiniteDimensional K V := Module.Finite.of_finite
    letI : FiniteDimensional L W := Module.Finite.of_finite
    by_cases z : finrank K V = 0
    · letI : Subsingleton V := finrank_zero_iff.mp z
      refine ⟨matchingBasis τ eq,fun x y => ?_⟩
      rw [Subsingleton.elim x 0,map_zero,B.zero_left,E.zero_left,map_zero]
    letI : Nontrivial V := finrank_pos_iff.mp (show 0 < finrank K V by omega)
    letI : Nontrivial W := finrank_pos_iff.mp (show 0 < finrank L W by omega)
    obtain ⟨x,hx⟩ := norm_one B bn bh
    obtain ⟨y,hy⟩ := norm_one E en eh
    let P := unitPart B x hx
    let R := unitPart E y hy
    have d := P.split.finrank_eq
    have t := R.split.finrank_eq
    rw [finrank_prod,finrank_self] at d t
    obtain ⟨F,hF⟩ := ih (finrank K P.rest) (by omega) P.reduced R.reduced
      bn en bi ei bh eh rfl (by omega)
    refine ⟨join P R F,fun u v => ?_⟩
    obtain ⟨⟨a,u⟩,rfl⟩ := P.split.surjective u
    obtain ⟨⟨b,v⟩,rfl⟩ := P.split.surjective v
    rw [value,value,R.separate,P.separate,hF,map_add,map_mul,intertwine p _ _ _ bn en bi ei]
    rfl

end QIso.Supplement.Hermitian
