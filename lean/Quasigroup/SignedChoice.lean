import Quasigroup.SignedPrice

/-! The flag step uses any two of three available indices. Coordinates
are chosen only after taking the six auxiliary indices out of the active set. -/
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

variable [Module (ZMod p) K']
  {X : Type i} [AddCommGroup X] [DistribMulAction G X] [Module (ZMod p) X]
  {Y : Type m} [AddCommGroup Y] [DistribMulAction G Y] [Module (ZMod p) Y]

open Gluing Moving Module
variable {F : Component s I H} {form : Bool} {n cost idx : ℕ}
  {F' : Component s' I' H} {form' : Bool} {C' : Set I'} {i' j' : I'}

structure Choice (C : Set I) where
  J : Set I
  i : I
  j : I
  ok : Reserve C J i j
  done : Remains C J i j

omit [DecidableEq I] in
theorem exists_choice (room : 2 < C.ncard) : Nonempty (Choice C) := by
  obtain ⟨i,j,k,a,b,c,ij,ik,jk⟩ := (Set.two_lt_ncard_iff (s := C)).mp room
  let J := C \ {i,j}
  refine ⟨⟨J,i,j,⟨Set.diff_subset,a,b,ij,fun m => m.2 (by simp),fun m => m.2 (by simp)⟩,
    ⟨⟨k,c,by simp [ik.symm,jk.symm]⟩,?_⟩⟩⟩
  intro l m n
  by_contra e
  exact n ⟨m,by simpa only [Set.mem_insert_iff,Set.mem_singleton_iff] using e⟩

variable [Finite G] [Finite K] [Finite M]
  (T : Access P s ρ (profile form C)) (R₀ : Section G (X ⊗[ZMod p] Y) M)
  (q : Onto G (V I K) X) (r : Onto G (V I K) Y) (h : HasRoots F form C)
  (room : 2 < C.ncard) (top : F.region form C = ⊤)
  (cap : Nat.card (V I K)^2 ≤ cost) (unit : p ≤ cost)
  (budget : Nat.card (V I K)^6 ≤ idx) (dim : finrank (ZMod p) M ≤ n)

def one_flag : Tail (blind_stable ρ M) n cost idx := by
  let U := Classical.choice (exists_choice room)
  have a := (after_two h U.ok U.done).trans budget
  rw [top,Subgroup.relIndex_top_right] at a
  exact single_flag T R₀ q r h U.ok cap unit a dim


end QIso.Signed
