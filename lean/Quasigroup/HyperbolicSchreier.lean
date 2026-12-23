import Quasigroup.HyperbolicWord

/-! Schreier reduction without choosing a section. Every pair of short representatives may be used on the two sides of a subword. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Hyperbolic
universe u v w z
variable {G : Type w} [Group G] {R : Set G} {n m : ℕ} {g h : G}

theorem short_stabilizer {P D : Subgroup G} (stable : ∀ g ∈ R, g⁻¹ ∈ R)
    (cover : ∀ g ∈ Subgroup.closure R, ∃ a, Short R n a ∧ a⁻¹*g ∈ P)
    (reduce : ∀ g, Short R (n+1+n) g → g ∈ P → g ∈ D) :
    Subgroup.closure R ⊓ P ≤ D := by
  have bridge (g : G) (e : g ∈ Subgroup.closure R) :
      ∀ a b, Short R n a → Short R n b → b⁻¹*g*a ∈ P → b⁻¹*g*a ∈ D := by
    induction e using Subgroup.closure_induction with
    | mem g h =>
      intro a b ha hb
      exact reduce _ (((hb.inv stable).mul (.step h)).mul ha)
    | one =>
      intro a b ha hb
      exact reduce _ (((hb.inv stable).mul (Short.one.up (Nat.zero_le 1))).mul ha)
    | mul g h _ hh ig ih =>
      intro a b ha hb m
      obtain ⟨c,hc,u⟩ := cover _ ((Subgroup.closure R).mul_mem hh ha.inside)
      rw [← mul_assoc] at u
      have v : b⁻¹*g*c ∈ P := by
        have p := P.mul_mem m (P.inv_mem u)
        convert p using 1
        group
      convert D.mul_mem (ig c b hc hb v) (ih a c ha hc u) using 1
      group
    | inv g _ ih =>
      intro a b ha hb m
      have v : a⁻¹*g*b ∈ P := by
        convert P.inv_mem m using 1
        group
      convert D.inv_mem (ih b a hb ha v) using 1
      group
  intro g hg
  have h : Short R n 1 := Short.one.up (Nat.zero_le _)
  simpa only [inv_one,one_mul,mul_one] using bridge g hg.1 1 1 h h (by
    simpa only [inv_one,one_mul,mul_one] using hg.2)

end QIso.Hyperbolic

