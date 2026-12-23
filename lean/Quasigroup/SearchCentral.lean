import Quasigroup.SearchSource
import Quasigroup.SmallIntersection

/-! Intersect centralizers of listed image generators one at a time.
Each intersection is shortened before it is reused. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Soluble.Search
open Subgroup Linear Cross
universe u v w r
variable {G : Type u} [Group G] {Q : Type v} [Group Q] {π : G →* Q}
    {B L U X Z : Subgroup G} {A R : Subgroup Q}
    {M : Type w} [AddCommGroup M] {ρ : Rep G M} {N a p b : ℕ}

open Short Schreier
variable {J : Type r} [Group J] {S T V : List J}

namespace Source
variable (s : Source J G b)

def fixed (x : J) := (centralizer {s.proj x}).comap s.proj

def same (x g : J) := s.equal (s.proj g * s.proj x) (s.proj x * s.proj g)

theorem same_iff (x g : J) : s.same x g = true ↔ g ∈ s.fixed x :=
  (s.eq_iff _ _).trans mem_centralizer_singleton_iff.symm

theorem centers (x : G) :
    x ∈ cent (s.image V) ↔ ∀ g ∈ V, s.proj g * x = x * s.proj g := by
  constructor
  · exact fun m _ h => mem_centralizer_iff.mp m _ (s.of_member h)
  intro all
  have le : s.image V ≤ centralizer {x} :=
    (s.under V _).mpr fun _ h => mem_centralizer_singleton_iff.mpr (all _ h)
  exact mem_centralizer_iff.mpr fun _ m => mem_centralizer_singleton_iff.mp (le m)

def tighten (n : ℕ) (T : List J) (x : J) :=
  select s.member (intersection (s.same x) T n)

def central (n : ℕ) (T V : List J) : List J :=
  V.foldl (s.tighten n) (select s.member T)

theorem selected [Finite J] (T : List J) : (select s.member T).length ≤ b :=
  Nat.le_of_lt_succ ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
    ((Schreier.trim s.test _).trans_lt s.room))

variable [Finite J] {n : ℕ}

theorem central_short (T V : List J) : (s.central n T V).length ≤ b := by
  have k (V T : List J) (short : T.length ≤ b) : (V.foldl (s.tighten n) T).length ≤ b := by
    induction V generalizing T with
    | nil => exact short
    | cons _ _ ih => exact ih _ (s.selected _)
  exact k _ _ (s.selected T)

def Cheap (T V : List J) (n : ℕ) :=
  ∀ x ∈ V, Schreier.Small (groupOf T) (s.fixed x) n

omit [Finite J] in
theorem cuts (c : s.Cheap T V n) :
    groupOf (V.foldl (s.tighten n) T) = groupOf T ⊓ (cent (s.image V)).comap s.proj := by
  induction V generalizing T with
  | nil =>
    ext x
    simp only [List.foldl_nil,mem_inf,mem_comap,s.centers,List.not_mem_nil,
      IsEmpty.forall_iff,implies_true,and_true]
  | cons x V ih =>
    let B := s.tighten n T x
    have eq : groupOf B = groupOf T ⊓ s.fixed x :=
      (Short.generates s.test _).trans (intersection_result (s.same_iff _) (c x (.head _)))
    have next : s.Cheap B V n := by
      intro y m W sub sep
      exact c y (.tail _ m) W (fun w h => (eq.le (sub w h)).1) sep
    rw [List.foldl_cons,ih next,eq]
    ext g
    simp only [mem_inf,mem_comap,s.centers,List.forall_mem_cons,fixed,mem_centralizer_singleton_iff]
    exact ⟨fun ⟨⟨h,l⟩,r⟩ => ⟨h,l.symm,r⟩,fun ⟨h,l,r⟩ => ⟨⟨h,l.symm⟩,r⟩⟩

end Source

end QIso.Soluble.Search
