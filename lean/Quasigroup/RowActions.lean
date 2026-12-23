import Quasigroup.AffineCut
import Quasigroup.LinearForce

/-! From the actual input rows to the invariant used by the linear
argument. No action on the original points is required of a quotient. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Glue.Family
open Finset Active
universe u v w t r
variable {α : Type u} [Fintype α] {P : Table α} {V : Family P} {a h : ℕ}
    {K : V.Names → Type v} [∀ i, Group (K i)]
    {M : V.Names → Type w} [∀ i, Group (M i)]

abbrev Groups (V : Family P) (a : ℕ) (K : V.Names → Type v) [∀ i, Group (K i)] :=
  System K (fun j : V.Strip a => j.val)

structure Actions (A : V.Groups a K) where
  perm : ∀ i, K i →* Equiv.Perm (Batch V.label i)
  faithful : ∀ i, Function.Injective (perm i)
  restrict : ∀ j, ∀ x ∈ A.rows j, ∃ f : α → α, RowMap P P (V.row j.val) (V.row j.val) f ∧
    Set.EqOn f id ↑V.H.S ∧ ∀ i : ↥j.val, ∀ z : Batch V.label i.val,
      f z.val = (perm i.val (x i) z).val

def Maintains (A : V.Groups a K) := ∀ j : V.Strip a, ∀ i : ↥j.val,
  V.implies (j.val.erase i.val) i.val → Only (A.rows j) i

variable {A : V.Groups a K}

theorem Actions.forcing (s : Actions A) : Maintains A := by
  intro j i det x hx single
  obtain ⟨f,m,base,onpt⟩ := s.restrict j x hx
  have ident : RowMap P P (V.row j.val) (V.row j.val) id :=
    ⟨Set.bijOn_id _,fun _ _ _ _ => rfl⟩
  have equi : Set.EqOn f id (V.row (j.val.erase i.val)) := by
    intro y hy
    rcases in_scope.mp hy with h|h
    · exact base h
    obtain ⟨ne,mem⟩ := mem_erase.mp h
    let k : ↥j.val := ⟨V.label y,mem⟩
    have off : k ≠ i := fun e => ne (congrArg Subtype.val e)
    have e := onpt k ⟨y,rfl⟩
    rw [single k off,map_one] at e
    exact e
  have out := V.row_forces (erase_subset i.val j.val) det m ident equi
  funext k
  by_cases e : k = i
  · subst k
    apply s.faithful i.val
    change s.perm i.val (x i) = s.perm i.val 1
    rw [map_one]
    ext z
    exact (onpt i z).symm.trans (out _ z.property)
  exact single k e

namespace Maintains
variable (r : Maintains A)
include r

theorem restrict (π : ∀ i, M i →* K i) (inj : ∀ i, Function.Injective (π i)) :
    Maintains (A.region π) :=
  fun j i hi => A.region_only (r j i hi) π inj

theorem normalized (s : A.Normalized) : Maintains (A.region s.f) :=
  r.restrict s.f s.inj

theorem project [∀ i, Finite (K i)] (p : ℕ) (π : ∀ i, K i →* M i)
    (ker : ∀ i, (π i).ker = Socle.selected p (K i)) (full : A.Full) :
    Maintains (A.coarse π) :=
  fun j i hi => A.coarse_only (r j i hi) p π ker full

variable {k : Type t} [Field k] {E : V.Names → Type r}
    [∀ i, AddCommGroup (E i)] [∀ i, Module k (E i)]

theorem linear (L : V.Equations a k E) (e : ∀ i, E i → K i)
    (zero : ∀ i, e i 0 = 1) (inj : ∀ i, Function.Injective (e i))
    (lift : ∀ j, ∀ x ∈ L.legal j, (fun i : ↥j.val => e i.val (x i) : Tuple K j.val) ∈ A.rows j) :
    Retained L := by
  intro j i hi h x hx single
  have z := r j ⟨i,hi⟩ h _ (lift j x hx) (fun t ht => by
    rw [single t (fun a => ht (Subtype.ext a)),zero])
  exact funext fun t => inj t.val ((congrFun z t).trans (zero _).symm)

end Maintains
end QIso.Glue.Family
