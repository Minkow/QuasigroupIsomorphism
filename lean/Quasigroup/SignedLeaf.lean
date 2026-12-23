import Quasigroup.SignedCompile

/-! A complete argument for the large-image leaf supplies a small
frame and residual flag, with no solvability assumptions on test equations. -/
noncomputable section
set_option autoImplicit false
open scoped Classical TensorProduct
namespace QIso.Signed
open Module Congruence Congruence.Pairing Gluing Gluing.Patch Tensor
attribute [local instance] diagonal
universe u v w t l r m i j
variable {G : Type w} [Group G] {X : Type t} [AddCommGroup X]
    {p : ℕ} [Fact p.Prime] [Module (ZMod p) X] [DistribMulAction G X]
    {δ : Type i} {d b n c : ℕ}

open Short
variable {M : Type r} [AddCommGroup M] [Module (ZMod p) M] [DistribMulAction G M]
  {h L : ℕ}

structure Leaf (p : ℕ) [Fact p.Prime] (G M : Type*) [Group G]
    [AddCommGroup M] [Module (ZMod p) M] [DistribMulAction G M] (n h L : ℕ) where
  V : Type v
  [add : AddCommGroup V]
  [vec : Module (ZMod p) V]
  [finite : Finite V]
  [act : DistribMulAction G V]
  fixed : ℕ
  width : finrank (ZMod p) V ≤ h
  size : fixed ≤ h^2
  envelope : Envelope p G V (Fin fixed) L
  tail : Tail (blind_stable (action p G V) M) n L L

namespace Leaf
attribute [instance] add vec finite act

def pack [Finite X] [Fintype δ] (E : Envelope p G X δ d)
    (price : d ≤ L) (width : finrank (ZMod p) X ≤ h) (fixed : Fintype.card δ ≤ h^2)
    (tail : Tail (blind_stable (action p G X) M) n L L) :
    Leaf.{t} p G M n h L where
  V := X
  fixed := Fintype.card δ
  width := width
  size := fixed
  envelope := (show Envelope p G X δ L from
    ⟨E.frame,E.faithful,E.contains,E.price.trans price,E.square⟩).reindex (Fintype.equivFin δ).symm
  tail := tail

instance dim (D : Leaf p G M n h L) : FiniteDimensional (ZMod p) D.V :=
  Module.Finite.of_finite

variable (D : Leaf p G M n h L) [FiniteDimensional (ZMod p) M]
  (S : List G) (gen : groupOf S = ⊤) (P : Patch G M)

def reduce : FormReduction P S (ZMod p) D.V (Fin (count p M D.V)) (Fin 0)
    (Fin D.fixed) n L L L :=
  D.envelope.prepare D.tail S gen P

theorem tests_bound (rank : finrank (ZMod p) M ≤ h^2) :
    count p M D.V ≤ h^4 := count_le rank D.width

theorem correct [Finite G] (v : M) :
    (∀ g, P.error g = v ↔ ((D.reduce S gen P).solve v).val.denotes g) ∧
    ((D.reduce S gen P).solve v).val.number ≤ Nat.log2 (Nat.card G) + (L-1) := by
  refine ⟨((D.reduce S gen P).correct v).1,((D.reduce S gen P).correct v).2.trans ?_⟩
  apply Nat.add_le_add_right
  rw [Nat.log2_eq_log_two,Nat.log2_eq_log_two]
  exact Nat.log_mono_right (((D.reduce S gen P).tail.U P).card_le_card_group.trans
    (P.through (D.reduce S gen P).stable).card_le_card_group)

end Leaf

end QIso.Signed
