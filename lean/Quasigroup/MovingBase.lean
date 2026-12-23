import Quasigroup.CosetRounds
import Quasigroup.Consistency
import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.Data.Fintype.Prod

/-! Unknown-base pair consistency. Use common frames for the endpoint
isomorphisms and store each quadruple of source and target endpoints
separately. The number of rounds depends logarithmically on the order
of the base and the endpoint groups. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Consistency
variable {I G A : Type*} [Group G] [Group A] [MulAction G I]

abbrev Family (I G A : Type*) := G → Pairs (fun _ : I => A)

structure Compatible (R : Family I G A) : Prop where
  mul : ∀ g h x y a b c d, R g x y a b → R h (g • x) (g • y) c d →
      R (h*g) x y (c*a) (d*b)
  inv : ∀ g x y a b, R g x y a b → R g⁻¹ (g • x) (g • y) a⁻¹ b⁻¹

def series (R : Family I G A) (n : ℕ) : Family I G A := fun h => stage (R h) n

theorem Compatible.update {R : Family I G A} (h : Compatible R) :
    Compatible (fun g => refinePairs (R g)) where
  mul g k _ _ _ _ _ _ h₁ h₂ := compose (fun x => g • x) (·*·) (h.mul g k) h₁ h₂
  inv g _ _ _ _ h₁ := invert (MulAction.toPerm g) Inv.inv (h.inv g) h₁

theorem Compatible.propagate {R : Family I G A} (h : Compatible R) (n : ℕ) :
    Compatible (series R n) := by
  induction n with
  | zero => exact h
  | succ n ih => exact ih.update

abbrev Four (I : Type*) := (I × I) × (I × I)

def table (R : Family I G A) (q : Four I) : Set (G × A × A) :=
  {p | p.1 • q.1.1 = q.2.1 ∧ p.1 • q.1.2 = q.2.2 ∧ R p.1 q.1.1 q.1.2 p.2.1 p.2.2}

theorem Compatible.closed {R : Family I G A} (h : Compatible R) (q : Four I) :
    Closed (table R q) := by
  rintro ⟨g,a,b⟩ ⟨hg₁,hg₂,hg⟩ ⟨k,c,d⟩ ⟨hk₁,hk₂,hk⟩ ⟨l,r,s⟩ ⟨hl₁,hl₂,hl⟩
  dsimp only at hg₁ hg₂ hg hk₁ hk₂ hk hl₁ hl₂ hl
  have hi := h.inv k _ _ _ _ hk
  rw [hk₁,hk₂,← hl₁,← hl₂] at hi
  have e₁ : (k⁻¹*l) • q.1.1 = q.1.1 := by rw [mul_smul,hl₁,← hk₁,inv_smul_smul]
  have e₂ : (k⁻¹*l) • q.1.2 = q.1.2 := by rw [mul_smul,hl₂,← hk₂,inv_smul_smul]
  have ht := h.mul l k⁻¹ _ _ _ _ _ _ hl hi
  have hc := h.mul (k⁻¹*l) g _ _ _ _ a b ht (by rw [e₁,e₂]; exact hg)
  simp only [table,Set.mem_setOf_eq,Prod.fst_mul,Prod.snd_mul,Prod.fst_inv,Prod.snd_inv,
    mul_assoc]
  exact ⟨by rw [mul_smul,e₁,hg₁],by rw [mul_smul,e₂,hg₂],hc⟩

omit [Group A] in
theorem table_down (R : Family I G A) (n : ℕ) (q : Four I) :
    table (series R (n+1)) q ⊆ table (series R n) q :=
  fun _ h => ⟨h.1,h.2.1,h.2.2.1⟩

omit [Group A] in
theorem table_recover {R S : Family I G A} (eq : table R = table S) : R = S := by
  funext g x y a b
  apply propext
  let q : Four I := ((x,y),(g • x,g • y))
  have h : (g,a,b) ∈ table R q ↔ (g,a,b) ∈ table S q := by rw [eq]
  simpa [table,q] using h

variable [Fintype I] [Fintype G] [Fintype A]

theorem Compatible.rounds {R : Family I G A} (h : Compatible R) :
    ∃ n ≤ (Fintype.card I)^4 *
        (Nat.log 2 (Fintype.card G * (Fintype.card A)^2)+1),
      ∀ g, stage (R g) (n+1) = stage (R g) n := by
  obtain ⟨n,hn,he⟩ := bounded_rounds (fun i => table (series R i))
    (fun i => (h.propagate i).closed) (table_down R)
  simp only [Four,Fintype.card_prod] at hn
  rw [show (Fintype.card I)^4 =
    (Fintype.card I*Fintype.card I)*(Fintype.card I*Fintype.card I) by ring,sq]
  exact ⟨n,hn,congrFun (table_recover he)⟩

theorem Compatible.diagonal {R : Family I G A} (h : Compatible R)
    (hn : ∀ g, Nonempty (Network (R g))) :
    ∃ n ≤ (Fintype.card I)^4 *
        (Nat.log 2 (Fintype.card G * (Fintype.card A)^2)+1),
      ∀ g, (∃ s, Satisfies (R g) s) ↔ ∀ x, ∃ a, stage (R g) n x x a a := by
  obtain ⟨n,hb,he⟩ := h.rounds
  refine ⟨n,hb,fun g => ?_⟩
  obtain ⟨N⟩ := hn g
  exact N.solved n (he g)

end QIso.Consistency
