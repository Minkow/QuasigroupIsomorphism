import Supplement.Primitive.Square
import Supplement.Primitive.Section

/-!
# The simple section of the wreath square

The derived group cannot switch the two copies. A normal subgroup
missing the left factor centralizes it inside the base, and hence
centralizes the whole base by symmetry. A switch cannot do so.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Primitive
open Subgroup Equiv Diagonal Factors Overlap
universe u v
variable {G T : Type u} [Group G] [Group T] {n r : ℕ}
variable {f : T →* G}
namespace Square
open SemidirectProduct

theorem derived_base : _root_.commutator (W G) ≤ (inl : G × G →* W G).range := by
  rw [range_inl_eq_ker_rightHom]
  refine commutator_le.mpr fun a _ b _ => ?_
  rw [MonoidHom.mem_ker,map_commutatorElement,commutatorElement_eq_one_iff_mul_comm,mul_comm]

theorem stable (nf : f.range.Normal) :
    _root_.commutator (W G) ≤ (leftCopy.comp f).range.normalizer := by
  have conj (a b : G) (w : W G) (k : w ∈ (leftCopy.comp f).range) :
      base a b * w * (base a b)⁻¹ ∈ (leftCopy.comp f).range := by
    obtain ⟨t,rfl⟩ := k
    rw [MonoidHom.comp_apply,conjugate_left]
    obtain ⟨x,h⟩ := nf.conj_mem (f t) ⟨t,rfl⟩ a
    exact ⟨x,congrArg leftCopy h⟩
  apply derived_base.trans
  rintro _ ⟨⟨a,b⟩,rfl⟩
  change base a b ∈ _
  apply mem_normalizer_iff.mpr
  intro w
  refine ⟨conj a b w, fun z => ?_⟩
  simpa [←base_inv,mul_assoc] using conj a⁻¹ b⁻¹ _ z

variable (N : Subgroup (W G))

theorem commutes_first [N.Normal] (p : N.comap leftCopy = ⊥)
    (center : ∀ a : G, (∀ t, a * t * a⁻¹ = t) → a = 1)
    {a b : G} (h : base a b ∈ N) : a = 1 := by
  apply center
  intro t
  have l : a * t * a⁻¹ * t⁻¹ ∈ N.comap leftCopy := by
    rw [mem_comap,map_mul,map_inv,←conjugate_left a b]
    exact (commutator_le_inf N ⊤ (commutator_mem_commutator h (mem_top _))).1
  rwa [p,mem_bot,mul_inv_eq_one] at l

theorem left_meets [Nontrivial G] (nn : N.Normal) (nz : N ≠ ⊥)
    (center : ∀ a : G, (∀ t, a * t * a⁻¹ = t) → a = 1) :
    N.comap leftCopy ≠ ⊥ := by
  intro p
  have vanishes (w : W G) (z : w ∈ N) (d : w ∈ (inl : G × G →* W G).range) : w = 1 := by
    obtain ⟨⟨a,b⟩,rfl⟩ := d
    have a1 := commutes_first N p center (a := a) (b := b) z
    have b1 := commutes_first N p center (a := b) (b := a)
      ((swap_base a b) ▸ (nn.conj_mem (base a b) z (turn G)))
    rw [a1,b1]
    exact base_one
  apply nz
  apply bot_unique
  intro w z
  apply mem_bot.mpr
  obtain ⟨a,b,rfl|rfl⟩ := split w
  · exact vanishes _ z ⟨(a,b),rfl⟩
  obtain ⟨t,m⟩ := exists_ne (1 : G)
  have v := vanishes _
    (commutator_le_inf N ⊤ (commutator_mem_commutator z (mem_top (leftCopy t)))).1
    (derived_base (commutator_mem_commutator (mem_top _) (mem_top _)))
  have y := mul_inv_eq_one.mp (show _ * (leftCopy t)⁻¹ = 1 from v)
  rw [mul_inv_rev, mul_assoc (base a b) (turn G),mul_assoc,
    ←mul_assoc (turn G * _),swap_left] at y
  have l := congrArg (fun u : W G => u.left.1) y
  exact (m (by simpa [base,rightCopy,leftCopy] using l.symm)).elim

theorem square_section [Nontrivial G] (s : Section f) (nf : f.range.Normal)
    (center : ∀ a : G, (∀ t, a * t * a⁻¹ = t) → a = 1) : Section (leftCopy.comp f) where
  faithful := left_inj.comp s.faithful
  essential N nn nz := by
    have l := s.essential _ (nn.comap leftCopy) (left_meets N nn nz center)
    rintro _ ⟨t,rfl⟩
    exact l ⟨t,rfl⟩
  stable := stable nf

end Square

end QIso.Supplement.Primitive
