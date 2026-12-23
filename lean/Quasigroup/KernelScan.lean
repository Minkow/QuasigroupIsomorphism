import Quasigroup.KernelDescent

/-! Inspect the image algebra before choosing a kernel. If the
image is a field, no kernel is needed. Otherwise record all the cuts. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Soluble.Linear
open Cross Tensor
universe u v w z
variable {G : Type u} [Group G] {M : Type v} [AddCommGroup M]
    {I : Type w} {H : Subgroup G} {ρ : Rep G M} {N : ℕ}

local notation "End" => AddMonoid.End
variable {D : Subring (End M)} {U V : AddSubgroup M} {f : End M}

variable (comm : Commutative D) (cl : Closed D U) (pos : U ≠ ⊥) (proper : U ≠ ⊤)
    {p : ℕ} [Fact p.Prime]

def fieldAction (D : Subring (End M)) :=
  ∀ f ∈ D, ∀ x : M, x ≠ 0 → f x = 0 → f = 0

inductive Decision (D : Subring (End M)) (n : ℕ) where
  | field : fieldAction D → Decision D n
  | kernels : Trace D ⊤ n → Decision D n

variable [Finite M] [Nontrivial M]

def scan (comm : Commutative D) (k : ∀ x : M, p • x = 0)
    (n : ℕ) (size : Nat.card M ≤ 2^n) : Decision D n := by
  have c : Closed D ⊤ := fun x _ => AddSubgroup.mem_top x
  have h : (⊤ : AddSubgroup M) ≠ ⊥ := top_ne_bot
  letI := commImage comm c
  letI := image_live comm c h
  letI := exponent comm c h k
  letI := ZMod.algebra (image comm c) p
  letI : Finite (End (⊤ : AddSubgroup M)) :=
    Finite.of_injective (fun f : End (⊤ : AddSubgroup M) => ⇑f) DFunLike.coe_injective
  match CommutativeScan.inspect (ZMod p) (image comm c) with
  | .field a =>
    exact .field fun f mf x ne z => AddMonoidHom.ext (fun y =>
      scalarTest comm c a f mf x (AddSubgroup.mem_top _) ne z y (AddSubgroup.mem_top _))
  | .divisor x ne bad =>
    match fromBad comm c x ne bad with
    | .done a => exact (a.strict rfl).elim
    | .shrink f m alive lt =>
      cases n with
      | zero => exact (Finite.one_lt_card.not_ge size).elim
      | succ n =>
        have small : Nat.card (⊤ ⊓ f.ker : AddSubgroup M) ≤ 2^n := by
          have v := half lt
          rw [AddSubgroup.card_top] at v
          rw [pow_succ'] at size
          exact Nat.le_of_mul_le_mul_left (v.trans size) (by decide)
        let q := descend comm k n _ (c.restrict m) alive lt.ne small
        refine .kernels ⟨_,q.atom,f::q.tests,?_,?_,Nat.succ_lt_succ q.short⟩
        · intro g mg
          rcases List.mem_cons.mp mg with rfl|w
          · exact m
          exact q.legal g w
        intro v
        rw [q.exact,List.forall_mem_cons]
        exact and_assoc

omit [Finite M] [Nontrivial M] in
theorem fieldAction.free (a : fieldAction (ring ρ H)) (faith : Function.Injective ρ) :
    FreeOn ρ H := by
  intro g hg ne x eq
  by_contra nz
  have e := a _ ((ring ρ H).sub_mem (generator hg) (ring ρ H).one_mem)
    x nz (sub_eq_zero.mpr eq)
  exact ne (faith ((MonoidHom.mem_ker.mp ((act_iff ρ g).mp (sub_eq_zero.mp e))).trans
    (map_one ρ).symm))

theorem split_or_small [Finite G] [H.Normal] (ab : ∀ x y : H, x*y = y*x)
    (faith : Function.Injective ρ) (k : ∀ x : M, p • x = 0) (e : Powers ρ N)
    (n : ℕ) (size : Nat.card M ≤ 2^n) :
    Breaks ρ ∨ (FreeOn ρ H ∧ IsCyclic H ∧ Nat.card H ≤ N) := by
  match scan (abelian ρ ab) k n size with
  | .field a =>
    have b := a.free faith
    exact Or.inr ⟨b,b.cyclic ab,b.size e ab⟩
  | .kernels q => exact Or.inl (split q.atom (abelian ρ ab) (normalized ρ H) all_commute)

end QIso.Soluble.Linear
