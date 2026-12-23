import Quasigroup.KernelImage

/-! Frobenius tests on successively smaller faithful images. The
returned list describes the kernel and has length below the bit bound. -/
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

theorem scalarTest (h : IsField (image comm cl)) :
    ∀ f ∈ D, ∀ x ∈ U, x ≠ 0 → f x = 0 → KillsOn f U := by
  letI := h.toField
  intro f mf x hx ne e y hy
  let q := (project comm cl).rangeRestrict ⟨f,mf⟩
  suffices z : q = 0 from congrArg (fun a : image comm cl => (a.val ⟨y,hy⟩).val) z
  have eq : q.val ⟨x,hx⟩ = 0 := Subtype.ext e
  by_contra nz
  apply ne
  have t := congrArg (fun a : image comm cl => (a.val ⟨x,hx⟩).val) (inv_mul_cancel₀ nz)
  change ((q⁻¹).val (q.val ⟨x,hx⟩)).val = x at t
  rw [eq,map_zero] at t
  exact t.symm

variable [Finite M]

def inspect (pos : U ≠ ⊥) (proper : U ≠ ⊤) (k : ∀ x : M, p • x = 0) : Check D U := by
  letI := commImage comm cl
  letI := image_live comm cl pos
  letI := exponent comm cl pos k
  letI := ZMod.algebra (image comm cl) p
  letI : Finite (End U) :=
    Finite.of_injective (fun f : End U => ⇑f) DFunLike.coe_injective
  match CommutativeScan.inspect (ZMod p) (image comm cl) with
  | .field h => exact .done ⟨cl,pos,proper,scalarTest comm cl h⟩
  | .divisor x ne bad => exact fromBad comm cl x ne bad

theorem half (h : V < U) : 2 * Nat.card V ≤ Nat.card U := by
  have lt := lt_of_not_ge fun c => h.ne (AddSubgroup.eq_of_le_of_card_ge h.le c)
  obtain ⟨j,e⟩ := AddSubgroup.card_dvd_of_le h.le
  have k : 2 ≤ j := by
    by_contra! t
    have r := Nat.mul_le_mul_left (Nat.card V) (show j ≤ 1 by omega)
    omega
  rw [e,mul_comm]
  exact Nat.mul_le_mul_left _ k

structure Trace (D : Subring (End M)) (U : AddSubgroup M) (n : ℕ) where
  space : AddSubgroup M
  atom : Atom D space
  tests : List (End M)
  legal : ∀ f ∈ tests, f ∈ D
  exact : ∀ x, x ∈ space ↔ x ∈ U ∧ ∀ f ∈ tests, f x = 0
  short : tests.length < n

def descend (comm : Commutative D) (k : ∀ x : M, p • x = 0) (n : ℕ)
    (U : AddSubgroup M) (cl : Closed D U) (pos : U ≠ ⊥) (proper : U ≠ ⊤)
    (size : Nat.card U ≤ 2^n) : Trace D U n := by
  induction n generalizing U with
  | zero =>
    haveI := U.nontrivial_iff_ne_bot.mpr pos
    exact (Finite.one_lt_card.not_ge size).elim
  | succ n ih =>
    match inspect comm cl pos proper k with
    | .done h => exact ⟨U,h,[],by simp,by simp,Nat.succ_pos _⟩
    | .shrink f m alive lt =>
      have small : Nat.card (U ⊓ f.ker : AddSubgroup M) ≤ 2^n := by
        rw [pow_succ'] at size
        exact Nat.le_of_mul_le_mul_left ((half lt).trans size) (by decide)
      let q := ih _ (cl.restrict m) alive (ne_of_lt (lt.trans_le le_top)) small
      refine ⟨_,q.atom,f::q.tests,?_,?_,Nat.succ_lt_succ q.short⟩
      · intro g mg
        rcases List.mem_cons.mp mg with rfl|w
        · exact m
        exact q.legal g w
      intro x
      rw [q.exact,List.forall_mem_cons]
      exact and_assoc

end QIso.Soluble.Linear
