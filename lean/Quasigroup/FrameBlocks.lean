import Quasigroup.LargeFrame

/-! The determinant-one transformations supported on a summand.
Conjugation moves the whole small subgroup into the large subgroup,
which fixes the prescribed support vectors and covectors. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Glue.Frame
open Module LinearMap
universe u v w t
variable {k : Type u} [Field k] {V : Type v} [AddCommGroup V] [Module k V]
    {F : Type w} [AddCommGroup F] [Module k F] {A B : Submodule k V}

variable {a : Pair k F V}

def block (U W : Submodule k V) : Subgroup (V ≃ₗ[k] V) where
  carrier := {g | LinearEquiv.det g = 1 ∧ (∀ x, g x-x ∈ U) ∧ ∀ x ∈ W, g x = x}
  one_mem' := ⟨map_one _,fun x => by simp,fun _ _ => rfl⟩
  mul_mem' := by
    rintro f g ⟨df,hf,wf⟩ ⟨dg,hg,wg⟩
    refine ⟨by rw [map_mul,df,dg,one_mul],?_,fun x hx =>
      (congrArg f (wg x hx)).trans (wf x hx)⟩
    intro x
    have e := U.add_mem (hf (g x)) (hg x)
    rw [sub_add_sub_cancel] at e
    exact e
  inv_mem' := by
    rintro g ⟨d,h,w⟩
    refine ⟨by rw [map_inv,d,inv_one],?_,fun x hx => g.symm_apply_eq.mpr (w x hx).symm⟩
    intro x
    have e := U.neg_mem (h (g.symm x))
    rw [g.apply_symm_apply,neg_sub] at e
    exact e

abbrev small (a : Pair k F V) := block (LinearMap.range a.1) (ker a.2)
abbrev fixes (A B : Submodule k V) := block B A

theorem Large.inside_support {U W : Submodule k V} (l : Large A B a U W) :
    block U W ≤ fixes A B := by
  rintro g ⟨d,h,w⟩
  exact ⟨d,fun x => l.inside (h x),fun x hx => w x (l.fixed hx)⟩

theorem Large.small_inside {U W : Submodule k V} (l : Large A B a U W) :
    small a ≤ block U W := by
  rintro g ⟨d,h,w⟩
  exact ⟨d,fun x => l.containing (h x),fun x hx => w x (l.idle hx)⟩

theorem Sends.maps {b : Pair k F V} {e : V ≃ₗ[k] V} (s : Sends a b e)
    {g : V ≃ₗ[k] V} (h : g ∈ small a) : e*g*e⁻¹ ∈ small b := by
  obtain ⟨d,u,w⟩ := h
  refine ⟨by rw [map_mul,map_mul,map_inv,d,mul_one,mul_inv_cancel],?_,?_⟩
  · intro y
    obtain ⟨x,rfl⟩ := e.surjective y
    change e (g (e.symm (e x))) - e x ∈ LinearMap.range b.1
    obtain ⟨z,hz⟩ := u x
    rw [e.symm_apply_apply,← map_sub,← hz,s.1]
    exact ⟨z,rfl⟩
  intro y hy
  obtain ⟨x,rfl⟩ := e.surjective y
  have hx : x ∈ ker a.2 := mem_ker.mpr ((s.2 x).symm.trans (mem_ker.mp hy))
  change e (g (e.symm (e x))) = e x
  rw [e.symm_apply_apply,w x hx]

variable [FiniteDimensional k V] [FiniteDimensional k F]

def Covers (A B : Submodule k V) (a : Pair k F V) (e : V ≃ₗ[k] V) :=
  ∃ U W : Submodule k V, IsCompl U W ∧
    finrank k W ≤ finrank k A + finrank k (V ⧸ B) ∧
    block U W ≤ fixes A B ∧ ∀ g ∈ small a, e*g*e⁻¹ ∈ block U W

theorem Good.covers {b : Pair k F V} (hb : Good A B b) (h : Valid a)
    (spare : finrank k F < finrank k V) : Covers A B a (move h spare b) := by
  obtain ⟨U,W,l⟩ := hb.enlarge
  exact ⟨U,W,l.pair,l.loss,l.inside_support,
    fun _ hg => l.small_inside ((sends_move h spare hb.left).maps hg)⟩

theorem fraction [Finite k] (room : finrank k F + finrank k A ≤ finrank k B)
    (h : Valid a) (spare : finrank k F < finrank k V) :
    Nat.card (Pair k F V) ≤ Nat.card k ^ cost F A B *
      {ω : Pair k F V | Covers A B a (move h spare ω)}.ncard := by
  letI : Finite (Pair k F V) := finite_space k _
  exact (density room).trans (Nat.mul_le_mul_left _ (Set.ncard_le_ncard
    (fun _ hg => Good.covers hg h spare)))

end QIso.Glue.Frame
