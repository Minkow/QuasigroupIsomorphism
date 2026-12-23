import Quasigroup.FrameSupport

/-! Two independent sets of free coordinates give many good pairs.
They are recovered on the original kernel, even when the embedding
has changed. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Glue.Frame
open Module LinearMap
universe u v w t
variable {k : Type u} [Field k] {V : Type v} [AddCommGroup V] [Module k V]
    {F : Type w} [AddCommGroup F] [Module k F] {A B : Submodule k V}

variable {a : Pair k F V}

theorem Valid.eval (h : Valid a) (x : F) : a.2 (a.1 x) = x := DFunLike.congr_fun h x

abbrev Rows (B : Submodule k V) (a : Pair k F V) := F →ₗ[k] ↥(B ⊓ ker a.2 : Submodule k V)
abbrev Q (A : Submodule k V) (a : Pair k F V) := A ⊔ LinearMap.range a.1
abbrev Cols (A : Submodule k V) (a : Pair k F V) := (V ⧸ Q A a) →ₗ[k] F

def shift (a : Pair k F V) (r : Rows B a) : F →ₗ[k] V :=
  a.1 + (B ⊓ ker a.2 : Submodule k V).subtype.comp r

theorem shifted (h : Valid a) (r : Rows B a) (x : F) : a.2 (shift a r x) = x := by
  change a.2 (a.1 x + (r x).val) = x
  rw [map_add,h.eval,mem_ker.mp (r x).property.2,add_zero]

def encode (a : Pair k F V) (z : Rows B a × Cols A a) : Pair k F V :=
  (shift a z.1, a.2 + (z.2.comp (Q A a).mkQ).comp (LinearMap.id - (shift a z.1).comp a.2))

theorem value (z : Rows B a × Cols A a) (x : V) :
    (encode a z).2 x = a.2 x + z.2 ((Q A a).mkQ (x - shift a z.1 (a.2 x))) := rfl

theorem Good.many (h : Good A B a) (z : Rows B a × Cols A a) : Good A B (encode a z) := by
  constructor
  · apply LinearMap.ext
    intro x
    change (encode a z).2 (shift a z.1 x) = x
    rw [value,shifted h.left,sub_self,map_zero,map_zero,add_zero]
  · intro x
    exact B.add_mem (h.into x) (z.1 x).property.1
  intro x hx
  have mem : x ∈ Q A a := le_sup_left (b := LinearMap.range a.1) hx
  rw [value,h.kills x hx,map_zero,sub_zero,Submodule.mkQ_apply,
    (Submodule.Quotient.mk_eq_zero _).mpr mem,map_zero,zero_add]

theorem value_kernel (z : Rows B a × Cols A a) {x : V} (hx : a.2 x = 0) :
    (encode a z).2 x = z.2 ((Q A a).mkQ x) := by
  rw [value,hx,map_zero,sub_zero,zero_add]

theorem encode_injective (h : Valid a) :
    Function.Injective (encode (B := B) (A := A) a) := by
  intro z w e
  apply Prod.ext
  · apply LinearMap.ext
    intro x
    have v : a.1 x + (z.1 x).val = a.1 x + (w.1 x).val :=
      DFunLike.congr_fun (congrArg Prod.fst e) x
    exact Subtype.ext (add_left_cancel v)
  apply LinearMap.ext
  intro y
  obtain ⟨x,rfl⟩ := (Q A a).mkQ_surjective y
  let u := x - a.1 (a.2 x)
  have hu : a.2 u = 0 := by unfold u; rw [map_sub,h.eval,sub_self]
  have eq : (Q A a).mkQ u = (Q A a).mkQ x := by
    have mem : a.1 (a.2 x) ∈ Q A a :=
      (show LinearMap.range a.1 ≤ Q A a from le_sup_right) ⟨_,rfl⟩
    unfold u
    rw [map_sub,Submodule.mkQ_apply (Q A a) (a.1 _),(Submodule.Quotient.mk_eq_zero _).mpr mem,sub_zero]
  rw [← eq,← value_kernel z hu,← value_kernel w hu,e]

end QIso.Glue.Frame
