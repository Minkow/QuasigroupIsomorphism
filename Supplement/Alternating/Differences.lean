import Supplement.Alternating.Edge
import Supplement.Alternating.Transitivity

/-!
# Recovering coordinate differences from a two-letter vector

Move the first letter twice, holding the other letters of the original
support fixed. The difference telescopes, including when the second
move returns to the starting letter.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Alternating
open Equiv Finset
universe v
variable {G I V : Type v} [Group G] [Fintype I] [AddCommGroup V]
  {σ : G →* Perm I} {ρ : G →* AddAut V}

structure Differences (σ : G →* Perm I) (ρ : G →* AddAut V) (u : I → I → V) : Prop where
  nonzero : ∃ i j, u i j ≠ 0
  sum : ∀ i j l, u i j + u j l = u i l
  equivariant : ∀ t i j, u (σ t i) (σ t j) = ρ t (u i j)

namespace Edge
variable (E : Edge σ ρ) {u : I → I → V}

def Carries (E : Edge σ ρ) (u : I → I → V) : Prop :=
  (∀ i, u i i = 0) ∧ ∀ t, u (σ t E.a) (σ t E.b) = ρ t (ρ E.g E.v - E.v)

theorem family (h : Cover σ) (large : 84 ≤ Fintype.card I) : ∃ u, E.Carries u := by
  have get (i j : I) : ∃ y : V, (i = j → y = 0) ∧
      ∀ t, σ t E.a = i → σ t E.b = j → y = ρ t (ρ E.g E.v - E.v) := by
    by_cases e : i = j
    · exact ⟨0,fun _ => rfl,fun t a b =>
        (E.diff ((σ t).injective (a.trans (e.trans b.symm)))).elim⟩
    obtain ⟨r,a,b⟩ := h.two large E.diff e
    refine ⟨ρ r (ρ E.g E.v - E.v),fun f => (e f).elim,fun t x y => E.pair.agree ?_⟩
    intro z m
    rw [mem_insert,mem_singleton] at m
    rcases m with rfl|rfl
    · exact a.trans x.symm
    exact b.trans y.symm
  choose f p using get
  exact ⟨f,fun i => (p i i).1 rfl,fun t => (p _ _).2 t rfl rfl⟩

variable {E}

theorem Carries.action (c : E.Carries u) (h : Cover σ) (large : 84 ≤ Fintype.card I)
    (t : G) (i j : I) : u (σ t i) (σ t j) = ρ t (u i j) := by
  by_cases e : i = j
  · rw [e,c.1,c.1,map_zero]
  obtain ⟨r,rfl,rfl⟩ := h.two large E.diff e
  rw [←Perm.mul_apply,←Perm.mul_apply,←map_mul,c.2,c.2,map_mul]
  rfl

omit [Fintype I] in
theorem Carries.value (c : E.Carries u) : u E.a E.b = ρ E.g E.v - E.v := by
  have z := c.2 1
  rw [map_one,map_one,Perm.one_apply,Perm.one_apply] at z
  exact z

theorem Carries.displacement (c : E.Carries u) (h : Cover σ) (large : 84 ≤ Fintype.card I)
    (t : G) (fix : ∀ i ∈ E.F, σ t i = i) :
    u E.a (σ t E.a) = ρ t E.v - E.v := by
  by_cases e : σ t E.a = E.a
  · have f : ρ t E.v = E.v := by
      apply E.start t
      intro i m
      rcases mem_insert.mp m with rfl|m
      · exact e
      exact fix _ m
    rw [e,c.1,f,sub_self]
  have small := E.size
  have room : (insert E.a E.F).card ≤ 20 := by have := card_insert_le E.a E.F; omega
  have away : σ t E.a ∉ E.F := fun m => E.left ((σ t).injective (fix _ m) ▸ m)
  obtain ⟨r,x,y⟩ := h.send large room (a := E.b) (b := σ t E.a)
    (by simp [E.diff.symm,E.right]) (by simp [e,away])
  have eq : ρ (r*E.g) E.v = ρ t E.v := by
    apply E.start.agree
    intro i m
    rw [map_mul,Perm.mul_apply]
    rcases mem_insert.mp m with rfl|m
    · rw [E.hit,x]
    rw [E.fixed _ m,y i (mem_insert_of_mem m),fix _ m]
  have p := c.2 r
  rw [y _ (mem_insert_self _ _),x,map_sub,E.start r y] at p
  rw [p,←eq,map_mul]
  rfl

theorem Carries.start_sum (c : E.Carries u) (h : Cover σ) (large : 84 ≤ Fintype.card I)
    {l : I} (away : l ∉ E.F) (ne : E.b ≠ l) :
    u E.a E.b + u E.b l = u E.a l := by
  obtain ⟨t,a,b,f⟩ := h.two_off large (by have := E.size; omega : E.F.card ≤ 19)
    E.diff ne E.left E.right E.right away
  have d := c.displacement h large t f
  have e := c.displacement h large (t*E.g) (fun i m => by
    rw [map_mul,Perm.mul_apply,E.fixed _ m,f _ m])
  have r := c.2 t
  rw [a,b,map_sub] at r
  rw [a] at d
  rw [map_mul,Perm.mul_apply,E.hit,b,map_mul] at e
  rw [d,r,e]
  change _ = ρ t (ρ E.g E.v) - E.v
  abel

theorem differences (E : Edge σ ρ) (h : Cover σ) (large : 84 ≤ Fintype.card I) :
    ∃ u, Differences σ ρ u := by
  obtain ⟨u,c⟩ := E.family h large
  have push (g : G) {l : I} (away : l ∉ E.F) (ne : E.b ≠ l) :
      u (σ g E.a) (σ g E.b) + u (σ g E.b) (σ g l) = u (σ g E.a) (σ g l) := by
    rw [c.action h large,c.action h large,c.action h large,←map_add,
      c.start_sum h large away ne]
  refine ⟨u,⟨E.a,E.b,c.value.symm ▸ sub_ne_zero.mpr E.changed⟩,?_,c.action h large⟩
  intro i j k
  by_cases ij : i = j
  · rw [ij,c.1,zero_add]
  by_cases jk : j = k
  · rw [jk,c.1,add_zero]
  by_cases ik : i = k
  · obtain ⟨g,a,b⟩ := h.two large E.diff ij
    rw [←ik,←a,←b]
    exact push g E.left E.diff.symm
  have room : (insert E.a (insert E.b E.F)).card + 2 ≤ Fintype.card I := by
    have := E.size
    have := card_insert_le E.b E.F
    have := card_insert_le E.a (insert E.b E.F)
    omega
  obtain ⟨l,_,_,m,_⟩ := spare_pair room
  simp only [mem_insert,not_or] at m
  obtain ⟨g,rfl,rfl,rfl⟩ := h.three large E.diff (Ne.symm m.1) (Ne.symm m.2.1) ij ik jk
  exact push g m.2.2 (Ne.symm m.2.1)

end Edge
end QIso.Supplement.Alternating
