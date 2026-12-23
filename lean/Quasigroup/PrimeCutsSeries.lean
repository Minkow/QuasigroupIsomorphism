import Quasigroup.PrimeCutsResidual

/-! Reverse the derived series of the subgroup to be removed. The order of the layers is fixed in the original group, so each is normal there. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.PrimeCuts
open Subgroup Separation
universe u v w
variable {G : Type u} [Group G] {l a b c : ℕ}
set_option synthInstance.maxHeartbeats 125000
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 900000

variable {Y Z : Type u} [Group Y] [Group Z]

variable (f : G →* Y) (q t : ℕ)

def layer (i : ℕ) := derived (removed f q) (t-i)

instance (i : ℕ) : (layer f q t i).Normal := by
  unfold layer
  infer_instance

theorem finish : layer f q t t = removed f q := by rw [layer,Nat.sub_self]; rfl

theorem increasing : Monotone (layer f q t) := by
  have h : Antitone (derived (removed f q)) :=
    antitone_nat_of_succ_le (fun _ => commutator_le_self _)
  exact fun _ _ u => h (Nat.sub_le_sub_left u _)

theorem step {i : ℕ} (u : i < t) :
    ⁅layer f q t (i+1),layer f q t (i+1)⁆ = layer f q t i := by
  unfold layer
  rw [show t-i = (t-(i+1))+1 by omega,derived]

abbrev Split (f : G →* Y) (q : ℕ) :=
  G ⧸ removed f q ≃* Product.F f (finalPart G q) × Y

structure Series (f : G →* Y) (q t : ℕ) (A : Finset ℕ) where
  done : Endpoint f q t A
  start : layer f q t 0 = ⊥
  last : layer f q t t = removed f q
  below : layer f q t t ≤ f.ker
  increasing : Monotone (layer f q t)
  normal : ∀ i, (layer f q t i).Normal
  abelian : ∀ i, i < t → ⁅layer f q t (i+1),layer f q t (i+1)⁆ ≤ layer f q t i
  iso : Split f q
  commutes : ∀ x, (iso (QuotientGroup.mk x)).2 = f x
  kernel : ∀ x : f.ker, iso (QuotientGroup.mk x.val) = (QuotientGroup.mk x,1)
  image : ∀ x ∈ finalPart G q, iso (QuotientGroup.mk x) = (1,f x)

variable {q t f} {A : Finset ℕ}

def of_endpoint (e : Endpoint f q t A) : Series f q t A where
  done := e
  start := by rw [layer,Nat.sub_zero]; exact e.stops
  last := finish _ _ _
  below := by rw [finish]; exact inf_le_right
  increasing := increasing _ _ _
  normal _ := inferInstance
  abelian _ u := (step _ _ _ u).le
  iso := Product.direct f _ e.full
  commutes := Product.agrees f _ e.full
  kernel := Product.on_kernel f _ e.full
  image _ h := Product.on_group f _ e.full h

end QIso.PrimeCuts

