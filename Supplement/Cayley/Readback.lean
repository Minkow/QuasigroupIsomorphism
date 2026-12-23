import Supplement.Cayley.Generators

/-!
# A typed answer for two independently numbered groups

The returned representative is a multiplicative equivalence, and the
generators are multiplicative automorphisms. Re-encoding both recovers
the original table answer, including the order of the generator list.
-/
set_option autoImplicit false
namespace QIso.Supplement.Cayley
open Equiv Short Schreier
universe u v
variable {G : Type u} {H : Type v} [Group G] [Group H] {n : ℕ}
  (e : G ≃ Fin n) (d : H ≃ Fin n)

def Safe (s : State (Perm (Fin n))) : Prop :=
  ∀ p L, s = some (p,L) → (table e).Iso (table d) p ∧ groupOf L ≤ (table e).aut

def readback : (s : State (Perm (Fin n))) → Safe e d s →
    Option ((G ≃* H) × List (MulAut G))
  | none,_ => none
  | some (p,L),ok => some (decode e d p (ok p L rfl).1,generators e L (ok p L rfl).2)

variable (s : State (Perm (Fin n))) (ok : Safe e d s)

theorem readback_none : readback e d s ok = none ↔ s = none := by
  cases s with
  | none => simp [readback]
  | some a => cases a; simp [readback]

theorem readback_some {b : G ≃* H} {M : List (MulAut G)}
    (t : readback e d s ok = some (b,M)) :
    ∃ p L, ∃ i : s = some (p,L),
      b = decode e d p (ok p L i).1 ∧ M = generators e L (ok p L i).2 := by
  cases s with
  | none => contradiction
  | some a =>
    obtain ⟨p,L⟩ := a
    rw [readback,Option.some.injEq,Prod.mk.injEq] at t
    exact ⟨p,L,rfl,t.1.symm,t.2.symm⟩

variable (P : (G ≃* H) → Prop) (A : Subgroup (MulAut G)) (k : ℕ)

def Specification : Prop :=
  (readback e d s ok = none ↔ ¬ ∃ g, P g) ∧
  (∀ b M, readback e d s ok = some (b,M) →
    s = some (encode e d b,M.map (labelHom e)) ∧ P b ∧ groupOf M = A ∧
    (∀ g : G ≃* H, P g ↔ ∃ a ∈ groupOf M, a.trans b = g) ∧ M.length ≤ k)

theorem converted (reject : s = none ↔ ¬ ∃ g, P g)
    (positive : ∀ p L, ∀ i : s = some (p,L),
      P (decode e d p (ok p L i).1) ∧ (groupOf L).comap (labelHom e) = A ∧
      (∀ g, P g ↔ encode e d g ∈ coset p (groupOf L)) ∧ L.length ≤ k) :
    Specification e d s ok P A k := by
  refine ⟨(readback_none e d s ok).trans reject,?_⟩
  intro b M t
  obtain ⟨p,L,i,rfl,rfl⟩ := readback_some e d s ok t
  obtain ⟨u,g,c,l⟩ := positive p L i
  refine ⟨by rw [encode_decode,generator_labels]; exact i,u,
    (generated _ _ _).trans g,?_,(generator_length _ _ _).trans_le l⟩
  intro f
  have eq := coset_iff e d L (ok p L i).2 (decode e d p (ok p L i).1) f
  rw [encode_decode] at eq
  exact (c f).trans eq

theorem uncolored (exact_group : ∀ p L, s = some (p,L) → groupOf L = (table e).aut)
    (reject : s = none ↔ ¬ ∃ g, (table e).Iso (table d) g)
    (short : ∀ p L, s = some (p,L) → L.length ≤ k) :
    Specification e d s ok (fun _ => True) ⊤ k := by
  refine converted _ _ _ _ _ _ _ (reject.trans (not_congr ?_)) ?_
  · simp only [exists_iff e d,exists_true_iff_nonempty]
  intro p L i
  have iso := (ok p L i).1
  have g := exact_group p L i
  refine ⟨trivial,?_,?_,short p L i⟩
  · rw [←generated e L g.le]
    exact generated_full e L g
  intro a
  rw [g]
  exact iff_of_true trivial
    ((table e).iso_trans (table d) (table e) (encode_iso e d a) ((table e).iso_symm (table d) iso))

end QIso.Supplement.Cayley
