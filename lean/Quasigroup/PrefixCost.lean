import Quasigroup.Denominators

/-! Bounds for every prefix of the denominator history in §7. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Glue.Family
open Finset Active Factors
universe u v w
variable {α B G H : Type u} [Fintype α] {P : Table α} {V : Family P} {a : ℕ}
    {K : V.Names → Type u} [∀ i, Group (K i)]
    {A : V.Groups a K} [Group B] [Group G] [Group H] {e : V.Names → ℝ}

variable (V) (L : ℕ → Type u) [∀ j, Group (L j)] [∀ j, Finite (L j)]
    (b : ℕ → V.Names → ℝ) {n d : ℕ} {c : ℝ}

def Steps (n : ℕ) := ∀ j < n,
  Step V (L j) (L (j+1)) (fun i => b j i - b (j+1) i)

variable {V L b} (run : Steps V L b n)
include run

omit [Fintype α] [∀ j, Finite (L j)] in
theorem Steps.prefix {k : ℕ} (hk : k ≤ n) : Steps V L b k :=
  fun j h => run j (h.trans_le hk)

omit [Fintype α] [∀ j, Finite (L j)] in
theorem Steps.root_cost (Z : Finset V.Names) (root : ∀ i, V.implies Z i) :
    bits (L n) - bits (L 0) ≤ ∑ i ∈ Z, (b 0 i - b n i) := by
  have h := sum_le_sum (s := range n) fun j hj =>
    sub_le_iff_le_add'.mpr ((run j (mem_range.mp hj)).order Z root)
  rw [sum_range_sub (fun j => bits (L j)),sum_comm] at h
  simp_rw [sum_range_sub' (fun j => b j _) n] at h
  exact h

variable [Subsingleton (L 0)] (limit : Fintype.card α ≤ 2^d)
    (hc : 0 ≤ c) (cap : ∀ i, b 0 i ≤ c*d) (rest : ∀ i, 0 ≤ b n i)
include cap rest

omit [∀ j, Finite (L j)] in
include limit hc in
theorem Steps.order : bits (L n) ≤ c*d^2 := by
  obtain ⟨Z,_,size,all⟩ := V.roots
  have small : Z.card ≤ d := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    exact (Nat.le_mul_of_pos_right _ (card_pos.mpr V.H.present)).trans (size.trans limit)
  have t := run.root_cost Z all
  letI : Unique (L 0) := ⟨⟨1⟩,fun _ => Subsingleton.elim _ _⟩
  rw [show bits (L 0) = 0 by simp [bits],sub_zero] at t
  refine t.trans ((sum_le_sum (g := fun _ => c*d) (fun i _ =>
    (sub_le_self _ (rest i)).trans (cap i))).trans ?_)
  rw [sum_const,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr small) (by positivity : 0 ≤ c*d)).trans_eq
    (by ring)

theorem Steps.xi : Factors.xi (L n) ≤ 2*(c*d) := by
  letI : Nonempty α := ⟨V.H.present.choose⟩
  exact intermediate (P := P) L (fun j x => b j (V.label x))
    (fun _ _ => Subsingleton.elim _ _) (fun _ => cap _) (fun _ => rest _)
    (fun j hj => (run j hj).mass)

include limit hc in
theorem Steps.bounds {I : Type v} [Fintype I] {T : I → Type w} [∀ i, Group (T i)]
    [∀ i, Finite (T i)] [∀ i, IsSimpleGroup (T i)]
    (nonab : ∀ i, Diagonal.Nonabelian (T i)) (A : Subgroup (L n))
    (f : A →* (∀ i, T i)) (onto : Function.Surjective f) :
    bits (L n) ≤ c*d^2 ∧
      (∑ i, bits (T i)) ≤ Factors.xi (L n) ∧ Factors.xi (L n) ≤ 2*(c*d) :=
  ⟨run.order limit hc cap rest,section_bound nonab A f onto,run.xi cap rest⟩

end QIso.Glue.Family
