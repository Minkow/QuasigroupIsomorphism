import Quasigroup.CycleBound

/-! A common kernel which is minimal among nonzero common kernels.
The separating operators lie in the original ring. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Soluble.Linear
open Cross Tensor
universe u v w z
variable {G : Type u} [Group G] {M : Type v} [AddCommGroup M]
    {I : Type w} {H : Subgroup G} {ρ : Rep G M} {N : ℕ}

local notation "End" => AddMonoid.End
variable {D : Subring (End M)} {U V : AddSubgroup M} {f : End M}

def KillsOn (f : End M) (U : AddSubgroup M) := ∀ x ∈ U, f x = 0

def Closed (D : Subring (End M)) (U : AddSubgroup M) :=
  ∀ x, (∀ f ∈ D, KillsOn f U → f x = 0) → x ∈ U

def Central (D : Subring (End M)) (f : End M) :=
  ∀ g ∈ D, Commute g f

def Commutative (D : Subring (End M)) :=
  ∀ f ∈ D, Central D f

theorem Closed.restrict (a : Closed D U) (m : f ∈ D) : Closed D (U ⊓ f.ker) := by
  intro x h
  exact ⟨a x (fun g mg z => h g mg (fun y t => z y t.1)),h f m (fun _ t => t.2)⟩

theorem Closed.preserves (a : Closed D U) (c : Central D f) {x : M} (m : x ∈ U) :
    f x ∈ U := by
  apply a
  intro g h z
  change (g*f) x = 0
  rw [(c g h).eq,AddMonoid.End.coe_mul,Function.comp_apply,z x m,map_zero]

theorem Closed.kernel (m : f ∈ D) : Closed D f.ker :=
  fun _ h => h f m (fun _ t => t)

structure Atom (D : Subring (End M)) (U : AddSubgroup M) : Prop where
  closed : Closed D U
  pos : U ≠ ⊥
  strict : U ≠ ⊤
  minimal : ∀ f ∈ D, ∀ x ∈ U, x ≠ 0 → f x = 0 → KillsOn f U

theorem exists_atom [Finite M] (a : Closed D U) (p : U ≠ ⊥) (q : U ≠ ⊤) :
    ∃ V ≤ U, Atom D V := by
  let s := {V : AddSubgroup M | V ≤ U ∧ Closed D V ∧ V ≠ ⊥}
  obtain ⟨V,t,j⟩ := (Set.toFinite s).exists_minimalFor id s ⟨U,le_rfl,a,p⟩
  obtain ⟨le,c,n⟩ := t
  refine ⟨V,le,c,n,fun e => q (top_unique (e ▸ le)),?_⟩
  intro f m x hx nz z y hy
  have ne : V ⊓ f.ker ≠ ⊥ := by
    intro h
    have l : x ∈ V ⊓ f.ker := ⟨hx,z⟩
    rw [h] at l
    exact nz (AddSubgroup.mem_bot.mp l)
  have inV : V ≤ V ⊓ f.ker :=
    j (j := V ⊓ f.ker) ⟨inf_le_left.trans le,c.restrict m,ne⟩ inf_le_left
  exact (inV hy).2

theorem Atom.separates (a : Atom D U) (b : Atom D V) (ne : U ≠ V) :
    ∃ f ∈ D, KillsOn f V ∧ ∀ x ∈ U, f x = 0 → x = 0 := by
  have test : ∀ {X Y : AddSubgroup M}, Atom D X → Atom D Y → X ≤ Y → Y ≤ X := by
    intro X Y c d le
    haveI := X.nontrivial_iff_ne_bot.mpr c.pos
    obtain ⟨x,nz⟩ := exists_ne (0 : X)
    intro y hy
    apply c.closed
    intro g m z
    exact d.minimal g m x.val (le x.property) (fun e => nz (Subtype.ext e)) (z _ x.property) y hy
  by_contra! bad
  apply ne
  have le : U ≤ V := by
    intro x hx
    apply b.closed
    intro g m z
    obtain ⟨w,t,h,n⟩ := bad g m z
    exact a.minimal g m w t n h x hx
  exact le_antisymm le (test a b le)

end QIso.Soluble.Linear
