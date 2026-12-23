import Quasigroup.Triple

/-! The boundary built from actual row subspaces. Coordinates outside
each row are absent from the quotient, including in the dimension count. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Gluing
open Finset Module LinearMap Submodule
universe u v w x y
variable {k : Type u} [Field k] {I : Type v} {J : Type w}
    {E : I → Type x} [∀ i, AddCommGroup (E i)] [∀ i, Module k (E i)]
    {strip : J → Finset I}

abbrev Slice (E : I → Type x) (A : Finset I) := ∀ i : ↥A, E i.val

def read (k : Type u) [Field k] (E : I → Type x) [∀ i, AddCommGroup (E i)]
    [∀ i, Module k (E i)] (A : Finset I) : Space E →ₗ[k] Slice E A :=
  LinearMap.pi (fun i : ↥A => LinearMap.proj i.val)

theorem read_surj (T : Finset I) : Function.Surjective (read k E T) := by
  intro y
  let x : Space E := fun i => if hi : i ∈ T then y ⟨i,hi⟩ else 0
  exact ⟨x,by funext i; exact dif_pos i.property⟩

structure Rows (k : Type u) [Field k] (E : I → Type x) [∀ i, AddCommGroup (E i)]
    [∀ i, Module k (E i)] (strip : J → Finset I) where
  legal : ∀ j, Submodule k (Slice E (strip j))

namespace Rows
variable (L : Rows k E strip)
abbrev D (j : J) := Slice E (strip j) ⧸ L.legal j

def boundary : Space E →ₗ[k] Space L.D :=
  LinearMap.pi fun j => (L.legal j).mkQ.comp (read k E (strip j))

theorem value (x : Space E) (j : J) :
    L.boundary x j = (L.legal j).mkQ (read k E (strip j) x) := rfl

theorem onto (j : J) : Function.Surjective fun x => L.boundary x j := by
  intro y
  obtain ⟨t,rfl⟩ := (L.legal j).mkQ_surjective y
  obtain ⟨x,rfl⟩ := read_surj (k := k) (strip j) t
  exact ⟨x,rfl⟩

theorem target (x : Space E) (e : ∀ j, Slice E (strip j)) :
    L.boundary x = (fun j => (L.legal j).mkQ (e j)) ↔
      ∀ j, read k E (strip j) x - e j ∈ L.legal j := by
  exact funext_iff.trans (forall_congr' fun j => Submodule.Quotient.eq _)

theorem homogeneous (x : Space E) : L.boundary x = 0 ↔
    ∀ j, read k E (strip j) x ∈ L.legal j :=
  funext_iff.trans (forall_congr' fun _ => Submodule.Quotient.mk_eq_zero _)

def Determines (j : J) (v : I) :=
  ∀ x ∈ L.legal j, (∀ i, i.val ≠ v → x i = 0) → x = 0

variable [DecidableEq I]

theorem absent (j : J) {v : I} (hv : v ∉ strip j) : entry L.boundary j v = 0 := by
  ext x
  change (L.legal j).mkQ (read k E (strip j) (Pi.single v x)) = 0
  have e : read k E (strip j) (Pi.single v x) = 0 := by
    funext i
    exact Pi.single_eq_of_ne (fun g : i.val = v => hv (g ▸ i.property)) x
  rw [e,map_zero]

theorem injective {j : J} {v : I} (hv : v ∈ strip j) (d : L.Determines j v) :
    Function.Injective (entry L.boundary j v) := by
  apply LinearMap.ker_eq_bot.mp
  rw [LinearMap.ker_eq_bot']
  intro x hx
  have r : read k E (strip j) (Pi.single v x) ∈ L.legal j :=
    (Submodule.Quotient.mk_eq_zero _).mp hx
  have a := d _ r (fun i e => Pi.single_eq_of_ne e x)
  exact (Pi.single_eq_same v x).symm.trans (congrFun a ⟨v,hv⟩)

end Rows
end QIso.Gluing
