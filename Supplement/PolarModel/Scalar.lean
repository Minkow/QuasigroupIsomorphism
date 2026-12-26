import Supplement.PolarModel.Transport
import Supplement.Normalizer.Descent

/-!
# Identifying the scalar field

Density transports each K-scalar to a D-scalar. For the converse,
the image of a product of two displacements is a full singular
K-line. The product is D-linear after transport, so that line
already contains the D-line through its chosen generator.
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

theorem rank_one (s : Singular O x) (l : Free P x) (w : W) :
    Recognition.step O P.v x (Recognition.step O x P.u w) = O.B x w • x := by
  simp only [Recognition.step,O.B.add,O.B.scale,P.vu,l.2,s.1,O.B.flip_zero l.1,
    mul_zero,mul_one,add_zero,zero_smul]

theorem scalar_δ (r : Roots π p) (lin : ∀ g (c : D) x, ρ g (c • x) = c • ρ g x)
    (a b : W) (c : D) (v : V) : δ r (op ρ) a b (c • v) = c • δ r (op ρ) a b v := by
  change ρ (r.T a b) (c • v) - c • v = c • (ρ (r.T a b) v - v)
  rw [lin,smul_sub]

theorem line [Finite K] [Finite W] (k : Intertwines r ρ F)
    (lin : ∀ g (c : D) x, ρ g (c • x) = c • ρ g x) (i : Function.Injective F)
    (full : Function.Surjective F) :
    ∃ x, F x ≠ 0 ∧ ∀ d : D, ∃ c : K, F (c • x) = d • F x := by
  obtain ⟨L,_⟩ := fresh r.high O [] (by simp)
  obtain ⟨P,l,_⟩ := fresh r.high O [L.v] (by simp)
  have a := l.left (snd L)
  have b := l.right (snd L)
  have e (z : W) : F (O.B L.v z • L.v) =
      δ r (op ρ) P.v L.v (δ r (op ρ) L.v P.u (F z)) := by
    rw [←rank_one (snd L) l,k a,k b]
  have n : F L.v ≠ 0 := fun u => one_ne_zero (L.vu.symm.trans (by
    rw [show L.v = 0 from i (u.trans (map_zero _).symm),O.B.zero_left]))
  refine ⟨L.v,n,fun d => ?_⟩
  obtain ⟨z,h⟩ := full (d • F L.u)
  refine ⟨O.B L.v z,?_⟩
  rw [e,h,scalar_δ r lin,scalar_δ r lin,←e,L.vu,one_smul]

theorem scalar_field [Finite K] [Finite W] [Nontrivial V]
    {f : G →* Recognition.Derived O} {e : W ≃+ V}
    (d : Dense ρ D) (lin : ∀ g (c : D) x, ρ g (c • x) = c • ρ g x)
    (a : ∀ g x, e ((f g).val x) = ρ g (e x))
    (k : Intertwines r ρ e.toAddMonoidHom) :
    ∃ σ : K ≃+* D, ∀ c x, e (c • x) = σ c • e x := by
  choose b h using Implementer.transported_scalar f e a d
  obtain ⟨x,n,u⟩ := line k lin e.injective e.surjective
  have i := smul_left_injective D (show e x ≠ 0 from n)
  let t : K →+* D := {
    toFun := b
    map_zero' := i (by dsimp only; rw [←h,zero_smul,zero_smul,map_zero])
    map_one' := i (by dsimp only; rw [←h,one_smul,one_smul])
    map_add' := fun c d => i (by dsimp only; rw [←h,add_smul,map_add,h,h,add_smul])
    map_mul' := fun c d => i (by dsimp only; rw [←h,mul_smul,h,h,mul_smul]) }
  have onto : Function.Surjective t := by
    intro y
    obtain ⟨c,w⟩ := u y
    exact ⟨c,i ((h c x).symm.trans w)⟩
  exact ⟨RingEquiv.ofBijective t ⟨t.injective,onto⟩,h⟩

end QIso.Supplement.PolarModel
