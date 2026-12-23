import Quasigroup.SignedFixed
import Quasigroup.SignedFilter

/-! A detector for two rows on a signed square. The acting space used
in the probe equations can be any carrier mapping onto both parameter spaces. -/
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

structure Chart {I : Type v} [DecidableEq I]
    {G : Type w} [Group G] {H : Subgroup G}
    {p : ℕ} [Fact p.Prime] {W : Type l} [AddCommGroup W] [Module (ZMod p) W]
    (ρ : H →* (Module.End (ZMod p) W)ˣ) (K : Type u) [Field K]
    [DistribMulAction G (V I K)] (L : Set (Side × I)) where
  proj : W →+ band K L
  onto : Function.Surjective proj
  law : ∀ g : H, ∀ x, (proj ((ρ g).val x)).val = g.val • (proj x).val

theorem probes (R : Section G (V I K ⊗[ZMod p] V I K) M)
    (l : Levi s I G) (fixed : ∀ g : H, Steady P s (acts (V I K) g.val))
    (m : Clear P L) (n : Clear P N)
    (u : Supports s G d (P 0) L) (v : Supports s G e (P 3) N)
    (q : Chart ρ K L) (r : Chart ρ K N) {a : band K L} {b : band K N}
    (zero : signal s a.val b.val = 0) :
    Captured R (blind ρ M) (scan s d (P 2) a,scan s d (P 2) a)
      (scan s e (P 5) b,scan s e (P 5) b) := by
  obtain ⟨g,hg⟩ := l.middle_move P e
  obtain ⟨f,hf⟩ := l.last_move P e
  have ok : Ready R (paired P s d e L N) g f q.proj r.proj ρ := by
    refine ⟨q.onto,r.onto,pair_pass P R l d e,?_,
      ⟨_,_,spans _ _,spans _ _,lifts P m n u v hg hf⟩⟩
    intro t x y
    have k := (fixed t).covariant d e (a := q.proj x) (a' := q.proj ((ρ t).val x))
      (b := r.proj y) (b' := r.proj ((ρ t).val y)) (q.law t x) (r.law t y)
    have eq (c : G) : both (V I K) (V I K) c = (acts (V I K) c,acts (V I K) c) := rfl
    rw [eq g,eq f,hg,hf]
    exact k.prod k
  have h := correction_zero s d e (P 2) (P 3) zero
  exact ok.capture (a := a) (b := b) (Prod.ext h h)


end QIso.Signed
