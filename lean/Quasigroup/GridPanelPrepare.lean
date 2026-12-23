import Quasigroup.GridPanelPlan

/-! Translate the signed panel into a plan from an actual lift of the Levi copy. The group covering condition is used once, at precisely that lift. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.GridPanel
open Matrix Planes Planes.PlanarSL SliceLift Hyperbolic SignedPanel Parabolic
open Signed CentralOrbit Separation InnerLayer Extension
universe u v w
variable {K : Type u} [Field K] {I : Type v} [Fintype I] [DecidableEq I]
    {p m r a b k : ℕ} [Fact p.Prime] [CharP K p]
    {G : Type u} [Group G] {W : Type u} [Group W] {π : W →* G}
attribute [local instance] Test.field Test.char
set_option maxHeartbeats 1710000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 12100

open Corners
variable [Finite K] (large : 256*(b+1)^3 < a)
    (rank : Nat.card K ^ Fintype.card I ≤ k)
    (dim : Fintype.card I = 4*m) (big : 18 ≤ Fintype.card I)
    (threshold : a^8 < 2^(4*m-2)) (ratio : a*10 ≤ m^2*b)
    (e : I ≃ Fin 2 × PairIndex (Fin m))

variable {s : Shape K} [DistribMulAction G (V I K)]
    {F : Component s I G} {form : Bool}

include rank dim big threshold ratio in
def prepare (B : HasRoots F form Set.univ) (all : F.D = ⊤) (top : F.region form Set.univ = ⊤)
    (f : SpecialLinearGroup I K →* G) (law : Plays s f)
    (L : SpecialLinearGroup I K →* W) (hit : ∀ g, π (L g) = f g)
    (cov : Covers (fun i => L (planeOrder e K (fourTest K p i)))) :
    Plan π p a b k large := by
  letI : Module (ZMod p) K := Module.compHom K (ZMod.castHom (dvd_refl p) K)
  let T : Test W p a b := ⟨K,m,by omega,threshold,ratio,L.comp (planeOrder e K).toMonoidHom,cov⟩
  let q := fit T large
  let A := positions e q (first a)
  have cap := size (I := I) rank
  refine ⟨T,F.region form (SignedPanel.remaining A),SignedPanel.perfect B A (by omega),
    ?_,allow (panel B A p) ?_,?_,CutRouter.roots B rank (by omega) top (SignedPanel.remaining A)⟩
  · apply (SignedPanel.index B A (by omega) top).trans
    exact (Nat.pow_le_pow_left cap 14).trans (by rw [←pow_mul])
  · exact (Nat.pow_le_pow_left cap 2).trans (by rw [←pow_mul])
  intro i j
  obtain ⟨x,r⟩ := installed e q f (first a) law B all i j (p := p)
  refine ⟨x,?_⟩
  change π (L (axes e q K p (place p (width a) i x))) = _
  rw [hit]
  exact r

end QIso.GridPanel

