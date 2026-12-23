import Quasigroup.PlotBatch

/-! The size of the expanded formula before sharing repeated restrictions. Count each graph, each quadratic coordinate and every possible dictionary entry. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Plot
open Finset Fourier Energy
universe u v w t
variable {s : Shape.{u}} {B : Block.{u}}
variable {t : Shape.{u}} {Z : Type v}
open Restore
namespace Formula

def nodes : {s : Shape.{u}} → Formula Z s → ℕ
  | _, constant _ => 1
  | _, branch _ _ v => 1+∑ i, (v i).nodes

def cost : {s : Shape.{u}} → Formula Z s → ℕ
  | _, constant _ => 1
  | _, @branch _ _ _ n a _ v =>
      (1+n+a.k+a.m^a.k) + ∑ i, (v i).cost

def Budget (width k m : ℕ) : {s : Shape.{u}} → Formula Z s → Prop
  | _, constant _ => True
  | _, @branch _ _ _ n a _ v =>
    n ≤ width ∧ a.k ≤ k ∧ a.m ≤ m ∧ ∀ i, (v i).Budget width k m

theorem arity {s : Shape.{u}} {B : Block.{u}} (g : Chart (B::s)) :
    g.domain.length = s.length := Nat.succ.inj g.lower

variable {F : Formula Z s} {w k m : ℕ}

theorem expanded (h : F.Budget w k m) : F.nodes ≤ (w+1)^s.length := by
  induction F with
  | constant => simp [nodes]
  | @branch B s n a g v ih =>
    obtain ⟨d,_,_,r⟩ := h
    have t (i) : (v i).nodes ≤ (w+1)^s.length := by
      simpa only [arity] using ih i (r i)
    rw [nodes,List.length_cons,pow_succ',add_mul,one_mul,add_comm]
    apply Nat.add_le_add
    · apply (sum_le_sum (s := univ) (fun i _ => t i)).trans
      rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
      exact Nat.mul_le_mul_right _ d
    exact Nat.one_le_pow _ _ (Nat.succ_pos _)

theorem storage (h : F.Budget w k m) :
    F.cost ≤ (1+w+k+m^k)*F.nodes := by
  induction F with
  | constant => simp only [cost,nodes,mul_one]; omega
  | @branch B s n a g v ih =>
    obtain ⟨d,b,c,r⟩ := h
    rw [cost,nodes,mul_add,mul_one,mul_sum]
    refine Nat.add_le_add ?_ (sum_le_sum fun i _ => ih i (r i))
    have t := (Nat.pow_le_pow_left c a.k).trans (Nat.pow_le_pow_right (a.positive.trans_le c) b)
    omega

theorem bounded (h : F.Budget w k m) :
    F.cost ≤ (1+w+k+m^k)*(w+1)^s.length :=
  (storage h).trans (Nat.mul_le_mul_left _ (expanded h))

end Formula

end QIso.Plot

