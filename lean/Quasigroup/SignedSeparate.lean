import Quasigroup.SignedVisible

/-! Two independent signed spaces can have different forms, fields,
and ranks. For a generator acting on only one side, the other may be idle. -/
noncomputable section
set_option autoImplicit false
open scoped Classical TensorProduct
namespace QIso.Signed
open Parabolic Parabolic.Side Detection Tensor
universe u v w r l i j t m
variable {K : Type u} [Field K] {I : Type v} [DecidableEq I]
  {s : Shape K} {i j k a b c : I} {d e f : Side} {x y : K}
local notation "End" => AddMonoid.End

variable [Fintype I]

variable {G : Type w} [Group G] [DistribMulAction G (V I K)]

variable {p : ℕ} [Fact p.Prime] [Module (ZMod p) K]
  {M : Type r} [AddCommGroup M] [Module (ZMod p) M] [DistribMulAction G M]
attribute [local instance] Tensor.diagonal
local notation "VV" => (V I K ⊗[ZMod p] V I K)

open Congruence
variable {P : Fin 6 ↪ I} {L N : Set (Side × I)}
  {R : Section G (V I K ⊗[ZMod p] V I K) M}
  {H : Subgroup G}
  {W : Type l} [AddCommGroup W] [Module (ZMod p) W]
  {ρ : H →* (Module.End (ZMod p) W)ˣ}

variable {U : Side → Set (Side × I)}

variable {J B C : Set I}

variable {K' : Type t} [Field K'] {I' : Type j} [Fintype I'] [DecidableEq I']
  [DistribMulAction G (V I' K')] {s' : Shape K'} {U' : Side → Set (Side × I')}
  {P' : Fin 6 ↪ I'} {J' B' : Set I'}

def active (s : Shape K) (U : Side → Set (Side × I)) (J : Set I)
    (s' : Shape K') (U' : Side → Set (Side × I')) (J' : Set I') (g : G) :=
  (Located s U J g ∧ acts (V I' K') g = 1) ∨ (acts (V I K) g = 1 ∧ Located s' U' J' g)

omit [Module (ZMod p) K] in
theorem side_test (T : Access P s ρ U) (T' : Access P' s' ρ U')
    (a : Independent G (V I K) (V I' K')) (b : Independent G (V I' K') (V I K))
    {g : G} (m : active s U J s' U' J' g) :
    SidePair ρ (win (V I K) (V I' K') g) := by
  rcases m with ⟨u,v⟩|⟨u,v⟩
  · exact T.left a u v
  exact T'.right b v u

omit [Module (ZMod p) K] in
theorem quiet {g f : G} (sep : Disjoint J B)
    (a : Located s U J g ∨ acts (V I K) g = 1)
    (b : Located s U B f ∨ acts (V I K) f = 1) :
    (acts (V I K) g - 1) * (acts (V I K) f - 1) = 0 := by
  rcases a with a|a
  · rcases b with b|b
    · obtain ⟨d,e,i,j,x,_,hi,hj,hg⟩ := a
      obtain ⟨k,l,r,t,y,_,hr,ht,hf⟩ := b
      have ne {v w : I} (m : v ∈ J) (n : w ∈ B) : v ≠ w := fun h =>
        Set.disjoint_left.mp sep m (h.symm ▸ n)
      rw [hg,hf]
      exact disjoint s d e k l (ne hi hr) (ne hi ht) (ne hj hr) (ne hj ht) x y
    rw [b,sub_self,mul_zero]
  rw [a,sub_self,zero_mul]

omit [Module (ZMod p) K] in
theorem quiet_both {g f : G} (sep : Disjoint J B) (sep' : Disjoint J' B')
    (a : active s U J s' U' J' g) (b : active s U B s' U' B' f) :
    win (V I K) (V I' K') g * win (V I K) (V I' K') f = 0 :=
  Prod.ext (quiet (s := s) (U := U) sep (a.imp And.left And.left) (b.imp And.left And.left))
    (quiet (s := s') (U := U') sep' (a.symm.imp And.right And.right)
      (b.symm.imp And.right And.right))


end QIso.Signed
