import Quasigroup.MovingBase

/-! Cross-table consistency closed under ternary composition. The
middle source of an intermediate vertex can differ from the vertex
specified for the right-hand comparison. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Consistency
variable {I G A : Type*} [Group G] [Group A] [MulAction G I]

def Ternary (R : Family I G A) : Prop :=
  ∀ p q r i j k l a b c d e f, q • k = r • i → q • l = r • j →
    R p k l a b → R q k l c d → R r i j e f →
    R (p*q⁻¹*r) i j (a*c⁻¹*e) (b*d⁻¹*f)

variable {R : Family I G A} (h : Ternary R)
include h

theorem Ternary.update : Ternary (fun g => refinePairs (R g)) := by
  intro p q r i j k l a b c d e f u v s t w
  refine ⟨h _ _ _ _ _ _ _ _ _ _ _ _ _ u v s.1 t.1 w.1,fun z => ?_⟩
  let m := q⁻¹ • (r • z)
  have eq : q • m = r • z := smul_inv_smul q (r • z)
  obtain ⟨x,x₁,x₂⟩ := s.2 m
  obtain ⟨y,y₁,y₂⟩ := t.2 m
  obtain ⟨z',z₁,z₂⟩ := w.2 z
  exact ⟨x*y⁻¹*z',h _ _ _ _ _ _ _ _ _ _ _ _ _ u eq x₁ y₁ z₁,
    h _ _ _ _ _ _ _ _ _ _ _ _ _ eq v x₂ y₂ z₂⟩

theorem Ternary.propagate (n : ℕ) : Ternary (series R n) := by
  induction n with
  | zero => exact h
  | succ n ih => exact ih.update

theorem Ternary.closed (x : Four I) : Closed (table R x) := by
  rintro ⟨p,a,b⟩ ⟨p₁,p₂,hp⟩ ⟨q,c,d⟩ ⟨q₁,q₂,hq⟩ ⟨r,e,f⟩ ⟨r₁,r₂,hr⟩
  dsimp only at p₁ p₂ hp q₁ q₂ hq r₁ r₂ hr
  have u := q₁.trans r₁.symm
  have v := q₂.trans r₂.symm
  exact ⟨show (p*q⁻¹*r) • x.1.1 = x.2.1 by
      rw [mul_smul,mul_smul,← u,inv_smul_smul,p₁],
    show (p*q⁻¹*r) • x.1.2 = x.2.2 by rw [mul_smul,mul_smul,← v,inv_smul_smul,p₂],
    h _ _ _ _ _ _ _ _ _ _ _ _ _ u v hp hq hr⟩

theorem Ternary.rounds [Fintype I] [Fintype G] [Fintype A] :
    ∃ n ≤ (Fintype.card I)^4 *
        (Nat.log 2 (Fintype.card G * (Fintype.card A)^2)+1),
      ∀ g, stage (R g) (n+1) = stage (R g) n := by
  obtain ⟨n,hn,he⟩ := bounded_rounds (fun i => table (series R i))
    (fun i => (h.propagate i).closed) (table_down R)
  simp only [Four,Fintype.card_prod] at hn
  rw [show (Fintype.card I)^4 =
    (Fintype.card I*Fintype.card I)*(Fintype.card I*Fintype.card I) by ring,sq]
  exact ⟨n,hn,congrFun (table_recover he)⟩

end QIso.Consistency
