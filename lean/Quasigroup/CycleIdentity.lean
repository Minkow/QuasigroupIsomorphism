import Quasigroup.AdicDigit
import Mathlib.GroupTheory.GroupAction.Period

/-! A product identity on the original permutation module replaces
eigenvalue orders. The same identity holds on every section. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Soluble.Linear
open Cross Tensor
universe u v w z
variable {G : Type u} [Group G] {M : Type v} [AddCommGroup M]
    {I : Type w} {H : Subgroup G} {ρ : Rep G M} {N : ℕ}

def Powers (ρ : Rep G M) (N : ℕ) :=
  ∀ g : G, word ρ (fun i : ℕ => g^(i+1)) (List.range N) = 0

theorem extract (ρ : Rep G M) (g : G) {j : ℕ} (L R : List ℕ) :
    word ρ (fun i : ℕ => g^(i+1)) (L ++ j::R) =
      (act ρ (g^(j+1))-1) * word ρ (fun i : ℕ => g^(i+1)) (L++R) := by
  have h := word_comm (ρ := ρ) (s := fun i : ℕ => g^(i+1)) (x := g^(j+1)) L
    (fun _ _ => (Commute.refl g).pow_pow _ _)
  rw [word_append,word_cons,word_append,←mul_assoc,←(h.sub_left (Commute.one_left _)).eq,
    mul_assoc]

theorem cycle_length [Finite I] (size : Nat.card I ≤ N) (x : Equiv.Perm I) (i : I) :
    ∃ j ∈ List.range N, (x^(j+1)) i = i := by
  letI := Fintype.ofFinite I
  have pos := Nat.pos_of_dvd_of_pos (MulAction.period_dvd_orderOf x i) (orderOf_pos x)
  have le : MulAction.period x i ≤ N := by
    rw [MulAction.period_eq_minimalPeriod]
    rw [Nat.card_eq_fintype_card] at size
    exact Function.minimalPeriod_le_card.trans size
  refine ⟨MulAction.period x i-1,List.mem_range.mpr (by omega),?_⟩
  rw [Nat.sub_add_cancel pos]
  exact (MulAction.pow_smul_eq_iff_period_dvd (m := x) (a := i)
    (n := MulAction.period x i)).mpr dvd_rfl

theorem permutation [Finite I] (σ : G →* Equiv.Perm I) (R : Type z) [AddCommGroup R]
    (size : Nat.card I ≤ N) :
    letI := Adic.perm σ R
    Powers (additiveRep G (I → R)) N := by
  letI := Adic.perm σ R
  intro g
  apply AddMonoidHom.ext
  intro x
  funext i
  obtain ⟨j,m,f⟩ := cycle_length size (σ g⁻¹) i
  obtain ⟨L,T,e⟩ := List.append_of_mem m
  rw [e,extract]
  let y := wordAct (I → R) (fun k : ℕ => g^(k+1)) (L++T) x
  change y (σ (g^(j+1))⁻¹ i) - y i = 0
  rw [←inv_pow,map_pow,f,sub_self]

theorem Powers.section_of [DistribMulAction G M] {X : Type z} [AddCommGroup X]
    [DistribMulAction G X] (h : Powers (additiveRep G M) N) (r : Section G M X) :
    Powers (additiveRep G X) N := fun g =>
  r.word_zero (s := fun i : ℕ => g^(i+1)) (L := List.range N) (h g)

theorem Powers.pull {J : Type z} [Group J] (h : Powers ρ N) (f : J →* G) :
    Powers (ρ.comp f) N := by
  intro g
  have t : word (ρ.comp f) (fun i : ℕ => g^(i+1)) (List.range N) =
      word ρ (fun i : ℕ => (f g)^(i+1)) (List.range N) := by
    unfold word
    congr 1
    apply List.map_congr_left
    intro i _
    change act ρ (f (g^(i+1))) - 1 = _
    rw [map_pow]
  exact t.trans (h _)

end QIso.Soluble.Linear
