import Quasigroup.FibreOrderRank

/-! Respect the prescribed old correspondence on the permanent class. On every other class, pair the entries at equal positions in the two enumerations. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FibreOrder
open Geometry Glue Equiv Outline
universe u v w t
variable {α β γ V W Y : Type u} [Fintype α] [Fintype β] [Fintype γ]
  {P : Table α} {Q : Table β} {R : Table γ}
variable [Add V] [Add W] {A : Profile P V} {B : Profile Q W}
  {d : A.Names ≃ B.Names} {g : V ≃+ W}
  (m : Match A B d g) (b : A.Root ≃ B.Root)

def rename {i j : A.Names} (e : i = j) : A.Fibre i ≃ A.Fibre j where
  toFun x := ⟨x.val,x.property.trans e⟩
  invFun x := ⟨x.val,x.property.trans e.symm⟩
  left_inv _ := rfl
  right_inv _ := rfl

def map (i : A.Names) : A.Fibre i ≃ B.Fibre (d i) :=
  if h : i = A.zero then
    (rename h).trans (b.trans (rename ((congrArg d h).trans m.zero).symm))
  else pair (m.sizes i)

theorem old (i : A.Names) (x : A.Fibre i) (y : A.Root) (e : x.val = y.val) :
    (map m b i x).val = (b y).val := by
  have h := x.property.symm.trans ((congrArg A.name e).trans y.property)
  unfold map
  rw [dif_pos h]
  exact congrArg (fun r : A.Root => (b r).val) (Subtype.ext (show (rename h x).val = _ from e))

theorem index (i : A.Names) (o : i ≠ A.zero) (x : A.Fibre i) :
    rank (B.Fibre (d i)) (map m b i x) = rank (A.Fibre i) x := by
  unfold map
  rw [dif_neg o]
  exact position (m.sizes i) x

def lift : α ≃ β := assemble d (map m b)

theorem names (x : α) : d (A.name x) = B.name (lift m b x) :=
  (assembled_name d (map m b) x).symm

theorem roots (x : A.Root) : lift m b x.val = (b x).val := old m b (A.name x.val) ⟨x.val,rfl⟩ x rfl
end QIso.FibreOrder

