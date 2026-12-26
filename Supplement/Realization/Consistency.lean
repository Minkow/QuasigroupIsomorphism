import Supplement.Realization.Triangle

/-!
# Independence of the auxiliary direction

A common neighbour determines the relative normalization of two
vectors, even when their own line is unavailable. A fresh direction
joining two common neighbours shows independence of the choice.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Realization
open Module Submodule Polar Isometry Recognition
universe u v
variable {K V W : Type v} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]

variable {S : Cone K V} {T : Cone K W} {f : JoinMap S T}
  {x y z : V} {a b c : W}
variable {r t : V} {d u : W}

def Compatible (f : JoinMap S T) (x : V) (a : W) (y : V) (b : W) : Prop :=
  Lift f y b ∧ ∀ z c, Edge S x z → Edge S y z → Lift f z c →
    Lift f (x+z) (a+c) → Lift f (y+z) (b+c)

theorem through (h : Lift f x a) (k : Lift f y b) (l : Lift f z c) (j : Lift f t u)
    (e : Edge S x z) (r : Edge S y z) (i : Edge S x t) (p : Edge S y t)
    (m : t ∈ S.near z) (nx : t ∉ plane K x z) (ny : t ∉ plane K y z)
    (s : Lift f (x+z) (a+c)) (v : Lift f (y+z) (b+c)) (w : Lift f (x+t) (a+u)) :
    Lift f (y+t) (b+u) := by
  have q := h.triangle l j e i m nx s w
  exact l.triangle k j r.flip ⟨r.snd,i.snd,m,off_second nx⟩ p.rel (off_swap ny) v.swap q

theorem from_fresh {U : Submodule K V} (m : Fresh S U t)
    (a : x ∈ U) (b : z ∈ U) : t ∉ plane K x z :=
  fun k => m.1 (plane_le_of_both a b k)

variable [Finite V]

theorem compare_choices (h : Lift f x a) (k : Lift f y b) (l : Lift f z c)
    (e : Edge S x z) (i : Edge S y z) (s : Lift f (x+z) (a+c)) (v : Lift f (y+z) (b+c)) :
    Compatible f x a y b := by
  refine ⟨k,fun r d q p j w => ?_⟩
  let U := plane K x y ⊔ plane K z r
  letI : FiniteDimensional K V := Module.Finite.of_finite
  have size : finrank K U ≤ 4 :=
    (finrank_add_le_finrank_add_finrank _ _).trans
      ((Nat.add_le_add (plane_size K x y) (plane_size K z r)).trans (by decide))
  obtain ⟨t,m⟩ := S.aux U size
  have mx : x ∈ U := Submodule.mem_sup_left (plane_L K _ _)
  have my : y ∈ U := Submodule.mem_sup_left (plane_R K _ _)
  have mz : z ∈ U := Submodule.mem_sup_right (plane_L K _ _)
  have mr : r ∈ U := Submodule.mem_sup_right (plane_R K _ _)
  have xt := m.edge e.fst mx
  have yt := m.edge i.fst my
  obtain ⟨u,g,gu⟩ := h.complete xt
  have bv := through h k l g e i xt yt (S.flip (m.2.2 mz)) (from_fresh m mx mz)
    (from_fresh m my mz) s v gu
  exact through h k g j xt yt q p (m.2.2 mr) (off_rotate (from_fresh m mx mr) q.apart)
    (off_rotate (from_fresh m my mr) p.apart) gu bv w

theorem lift_at (h : Lift f x a) (v : Vertex S y) : ∃ b, Compatible f x a y b := by
  obtain ⟨z,m⟩ := S.aux (plane K x y) ((plane_size K x y).trans (by decide))
  have e := m.edge h.source (plane_L K _ _)
  have i := m.edge v (plane_R K _ _)
  obtain ⟨c,l,s⟩ := h.complete e
  obtain ⟨b,k,t⟩ := l.complete i.flip
  exact ⟨b,compare_choices h k l e i s t.swap⟩

theorem compatible_sum (h : Lift f x a) (k : Compatible f x a y b)
    (l : Compatible f x a z c) (p : Compatible f x a (y+z) d) (e : Edge S y z) : d = b+c := by
  let U := plane K y z ⊔ K ∙ x
  have size : finrank K U ≤ 4 := (grow _ _).trans (by have := plane_size K y z; omega)
  obtain ⟨t,m⟩ := S.aux U size
  have mx : x ∈ U := Submodule.mem_sup_right (mem_span_singleton_self _)
  have my : y ∈ U := Submodule.mem_sup_left (plane_L K _ _)
  have mz : z ∈ U := Submodule.mem_sup_left (plane_R K _ _)
  have xt := m.edge h.source mx
  have yt := m.edge e.fst my
  have zt := m.edge e.snd mz
  have st := m.edge e.sum (U.add_mem my mz)
  obtain ⟨u,g,gu⟩ := h.complete xt
  have b1 := (k.2 t u xt yt g gu).swap
  have b2 := (l.2 t u xt zt g gu).swap
  have off := off_swap (off_rotate (from_fresh m my mz) e.apart)
  have tot := g.triple k.1 l.1 yt.flip zt.flip e.rel off b1 b2
  rw [add_assoc,add_assoc] at tot
  exact g.unique st.flip.apart p.1 (p.2 t u xt st g gu).swap
    (g.triangle k.1 l.1 yt.flip zt.flip e.rel off b1 b2) tot

end QIso.Supplement.Realization
