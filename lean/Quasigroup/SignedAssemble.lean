import Quasigroup.SignedDescent

/-! Every allowed root in the original space supplies the six-auxiliary
moves for any retained region. Only the natural projection is used. -/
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
variable {F : Component s I G} {form : Bool} {n cost idx : ℕ}
  {F' : Component s' I' G} {form' : Bool} {C' : Set I'} {i' j' : I'}

omit [DecidableEq I] [Fintype I] in
theorem read_profile (a : (e,i) ∈ profile form C d) : i ∈ C ∧ Permit form d e := by
  cases form
  · exact ⟨a.1,.inr a.2⟩
  exact ⟨a,.inl rfl⟩

omit [Module (ZMod p) K] in
theorem HasRoots.levi (h : HasRoots F form Set.univ) : Levi s I G := by
  intro d i j ne x
  obtain ⟨g,_,v⟩ := h.move d (Set.mem_univ i) (Set.mem_univ j) ne (Set.Subset.refl _) x
  exact ⟨g,v⟩

def HasRoots.access (h : HasRoots F form Set.univ) (clear : Outside P C)
    (fix : ∀ g : H, OutsideFixed K C g.val)
    (keep : form = false → ∀ g : H, ∀ d, Preserves K I d g.val)
    (ch : Chart ρ K (whole C pos)) : Access P s ρ (profile form C) where
  levi := h.levi
  fixed g := ⟨F.iso g.val,fun d r x => fix g d (P r) (fun m => clear _ m r rfl) x⟩
  clear _ r _ _ m := clear _ (read_profile m).1 r
  available d r e k a x := by
    obtain ⟨m,t⟩ := read_profile a
    obtain ⟨g,_,y⟩ := h d e t (P r) trivial k trivial (clear _ m r).symm x
    exact ⟨g,y⟩
  chart d := by
    cases f : form
    · exact ch.part d (fun g => keep f g _)
    exact ch

end QIso.Signed
