import Quasigroup.Diagonal
import Mathlib.GroupTheory.Index
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Linarith

/-!
# A chain budget for nonabelian composition factors

An adjacent normal step costs zero if its quotient is abelian and
logarithmic index otherwise. We allow overpayment. Restriction and
passage to an image preserve the bound, even for a non-normal subgroup.
The splitting identity below prevents charging both a kernel and its
image for the same drop.
-/
noncomputable section
set_option autoImplicit false
namespace QIso.Factors
open Subgroup
universe u v
variable {G : Type u} [Group G] {H : Type v} [Group H]

def bits (G : Type*) [Group G] : ℝ := Real.logb 2 (Nat.card G)

def width (A B : Subgroup G) : ℝ := bits A - bits B

def NormalBelow (A B : Subgroup G) : Prop :=
  ∀ a ∈ A, ∀ b ∈ B, a * b * a⁻¹ ∈ B

inductive Paid : Subgroup G → Subgroup G → ℝ → Prop
  | link {A B : Subgroup G} {c : ℝ} (le : B ≤ A) (normal : NormalBelow A B)
      (hc : 0 ≤ c) (bill : ⁅A,A⁆ ≤ B ∨ width A B ≤ c) : Paid A B c
  | join {A B D : Subgroup G} {c e : ℝ} :
      Paid A B c → Paid B D e → Paid A D (c+e)

def Budget (G : Type*) [Group G] (c : ℝ) : Prop := Paid (⊤ : Subgroup G) ⊥ c

variable {A B : Subgroup G} {c : ℝ}

theorem Paid.le (h : Paid A B c) : B ≤ A := by
  induction h with
  | link le _ _ _ => exact le
  | join _ _ h k => exact k.trans h

theorem Paid.nonneg (h : Paid A B c) : 0 ≤ c := by
  induction h with
  | link _ _ hc _ => exact hc
  | join _ _ h k => exact add_nonneg h k

theorem Paid.widen (h : Paid A B c) {r : ℝ} (hr : c ≤ r) : Paid A B r := by
  have k : Paid B B (r-c) := by
    refine .link le_rfl ?_ (sub_nonneg.mpr hr) (.inr ?_)
    · exact fun _ hx _ hy => B.mul_mem (B.mul_mem hx hy) (B.inv_mem hx)
    · simpa [width] using sub_nonneg.mpr hr
  simpa using h.join k

theorem NormalBelow.map (h : NormalBelow A B) (f : G →* H) :
    NormalBelow (A.map f) (B.map f) := by
  rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩
  exact ⟨_,h a ha b hb,by simp⟩

theorem NormalBelow.comap (h : NormalBelow A B) (f : H →* G) :
    NormalBelow (A.comap f) (B.comap f) := by
  intro a ha b hb
  rw [mem_comap, map_mul, map_mul, map_inv]
  exact h _ ha _ hb

theorem derive_map (f : G →* H) (h : ⁅A,A⁆ ≤ B) :
    ⁅A.map f,A.map f⁆ ≤ B.map f := by
  rw [← Subgroup.map_commutator]
  exact map_mono h

theorem derive_comap (f : H →* G) (h : ⁅A,A⁆ ≤ B) :
    ⁅A.comap f,A.comap f⁆ ≤ B.comap f := by
  apply commutator_le.mpr
  intro x hx y hy
  rw [mem_comap, map_commutatorElement]
  exact h (commutator_mem_commutator (show f x ∈ A from hx) (show f y ∈ A from hy))

variable [Finite G] [Finite H]

theorem index_ne (A B : Subgroup G) : A.relIndex B ≠ 0 :=
  index_ne_zero_of_finite (H := A.subgroupOf B)

theorem width_index (le : B ≤ A) : width A B = Real.logb 2 (B.relIndex A) := by
  have hc := relIndex_mul_relIndex ⊥ B A bot_le le
  rw [relIndex_bot_left,relIndex_bot_left] at hc
  have h₁ : (Nat.card B : ℝ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  have h₂ : (B.relIndex A : ℝ) ≠ 0 := by exact_mod_cast index_ne B A
  unfold width bits
  rw [← hc,Nat.cast_mul,Real.logb_mul h₁ h₂,add_sub_cancel_left]

theorem width_nonneg (le : B ≤ A) : 0 ≤ width A B := by
  rw [width_index le]
  exact Real.logb_nonneg (by norm_num)
    (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (index_ne B A))

theorem width_map (f : G →* H) (le : B ≤ A) : width (A.map f) (B.map f) ≤ width A B := by
  rw [width_index (map_mono le),width_index le,← relIndex_comap (B.map f)]
  apply Real.logb_le_logb_of_le (by norm_num)
  · exact Nat.cast_pos.mpr (Nat.pos_of_ne_zero (index_ne _ _))
  · exact Nat.cast_le.mpr (relIndex_le_of_le_left (le_comap_map f B) (index_ne _ _))

theorem width_comap (f : H →* G) (le : B ≤ A) :
    width (A.comap f) (B.comap f) ≤ width A B := by
  rw [width_index (comap_mono le),width_index le,relIndex_comap]
  apply Real.logb_le_logb_of_le (by norm_num)
  · exact Nat.cast_pos.mpr (Nat.pos_of_ne_zero (index_ne _ _))
  · exact Nat.cast_le.mpr (relIndex_le_of_le_right (map_comap_le f A) (index_ne _ _))

theorem Paid.map (h : Paid A B c) (f : G →* H) : Paid (A.map f) (B.map f) c := by
  induction h with
  | link le norm hc bill =>
    exact .link (map_mono le) (norm.map f) hc
      (bill.imp (derive_map f) (fun h => (width_map f le).trans h))
  | join _ _ h k => exact h.join k

theorem Paid.comap (h : Paid A B c) (f : H →* G) :
    Paid (A.comap f) (B.comap f) c := by
  induction h with
  | link le norm hc bill =>
    exact .link (comap_mono le) (norm.comap f) hc
      (bill.imp (derive_comap f) (fun h => (width_comap f le).trans h))
  | join _ _ h k => exact h.join k

omit [Finite H] in
theorem bits_image_kernel (A : Subgroup G) (f : G →* H) :
    bits A = bits (A.map f) + bits (A.comap f.ker.subtype) := by
  have h := width_index (inf_le_right (a := f.ker) (b := A))
  rw [width,inf_relIndex_right,relIndex_ker] at h
  have he : bits (A.comap f.ker.subtype) = bits (f.ker ⊓ A : Subgroup G) := by
    rw [comap_subtype,← inf_subgroupOf_right,inf_comm A]
    exact congrArg (fun n : ℕ => Real.logb 2 (n:ℝ))
      (Nat.card_congr (subgroupOfEquivOfLe inf_le_left).toEquiv)
  rw [he]
  exact sub_eq_iff_eq_add.mp h

omit [Finite H] in
theorem width_split (f : G →* H) (A B : Subgroup G) :
    width (A.map f) (B.map f) + width (A.comap f.ker.subtype) (B.comap f.ker.subtype)
      = width A B := by
  unfold width
  linarith [bits_image_kernel A f,bits_image_kernel B f]

theorem Paid.split (h : Paid A B c) (f : G →* H) :
    ∃ x y, x + y ≤ c ∧ Paid (A.map f) (B.map f) x ∧
      Paid (A.comap f.ker.subtype) (B.comap f.ker.subtype) y := by
  induction h with
  | link le norm hc bill =>
    rcases bill with ab | big
    · exact ⟨0,0, by simpa,
        .link (map_mono le) (norm.map f) le_rfl (.inl (derive_map f ab)),
        .link (comap_mono le) (norm.comap _) le_rfl (.inl (derive_comap _ ab))⟩
    · refine ⟨_,_,?_,.link (map_mono le) (norm.map f) (width_nonneg (map_mono le)) (.inr le_rfl),
        .link (comap_mono le) (norm.comap _) (width_nonneg (comap_mono le)) (.inr le_rfl)⟩
      rwa [width_split]
  | join _ _ h k =>
    obtain ⟨x,y,hc,u,v⟩ := h
    obtain ⟨a,b,hd,w,z⟩ := k
    exact ⟨_,_,by linarith,u.join w,v.join z⟩

end QIso.Factors
