import Quasigroup.MovingSimple

/-! Cutting a homogeneous solution down to any collection of
connected components preserves membership. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Glue.Active
open Subgroup Factors Diagonal Consistency
universe u v w t s r
variable {I : Type u} {K : I → Type v} [∀ i, Group (K i)]
    {J : Type w} {strip : J → Finset I}

variable {G : Type t} [Group G] {H : Type s} [Group H]
    {π : H →* G} {D : Extension K π} {B : Extension.Tests π J} {A : System K strip}

namespace SimpleBuild
variable (F : SimpleBuild K) [Fintype I] [Nonempty J] (full : A.Full)

abbrev Blocks := (F.network full 1).Part

def mask (X : Finset (F.Blocks full)) (x : A.kernel) : A.kernel :=
  (F.kernel full).symm ((F.network full 1).patch (fun q =>
    F.kernel full (if q ∈ X then x else 1)))

def values : A.kernel →* (∀ i : F.Index, F.Factor i) :=
  F.pack.toMonoidHom.comp A.kernel.subtype

omit [Fintype I] [Nonempty J] in
theorem faithful : Function.Injective (F.values (A := A)) :=
  F.pack.injective.comp Subtype.val_injective

theorem masked (X : Finset (F.Blocks full)) (x : A.kernel) (i : F.Index) :
    F.values (F.mask full X x) i =
      if (F.network full 1).part i ∈ X then F.values x i else 1 := by
  change (F.kernel full (F.mask full X x)).val i = _
  rw [mask,Equiv.apply_symm_apply]
  change F.values (if (F.network full 1).part i ∈ X then x else 1) i = _
  split
  · rfl
  · rw [map_one,Pi.one_apply]

theorem add_mask (X : Finset (F.Blocks full)) (q : F.Blocks full) (hq : q ∉ X) (x : A.kernel) :
    F.mask full (insert q X) x = F.mask full {q} x * F.mask full X x := by
  apply F.faithful
  funext i
  rw [map_mul,Pi.mul_apply,F.masked,F.masked,F.masked]
  by_cases eq : (F.network full 1).part i = q
  · simp [eq,hq]
  · simp [eq]

theorem no_mask (x : A.kernel) : F.mask full ∅ x = 1 := by
  apply F.faithful
  funext i
  rw [F.masked,if_neg (Finset.notMem_empty _),map_one,Pi.one_apply]

theorem all_mask [Fintype (F.Blocks full)] (x : A.kernel) : F.mask full Finset.univ x = x := by
  apply F.faithful
  funext i
  rw [F.masked,if_pos (Finset.mem_univ _)]

end SimpleBuild
end QIso.Glue.Active
