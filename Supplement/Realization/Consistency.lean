import Supplement.Realization.Triangle

/-!
# Independence of the auxiliary direction

A common neighbour determines the relative normalization of two
vectors, even when their own line is unavailable. A fresh direction
joining two common neighbours shows independence of the choice.
When no such direction exists, it suffices that the singular
vectors already in the four-space are perpendicular there.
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

theorem triangle_sum (h : Lift f x a) (k : Lift f y b) (l : Lift f z c)
    (e : Edge S x z) (i : Edge S y z) (xy : Edge S x y) (o : z ∉ plane K x y)
    (s : Lift f (x+z) (a+c)) (v : Lift f (y+z) (b+c)) : Lift f (x+y) (a+b) :=
  l.triangle h k e.flip i.flip xy.rel (off_swap (off_rotate o xy.apart)) s.swap v.swap

variable [Finite V]

theorem compare_choices (h : Lift f x a) (k : Lift f y b) (l : Lift f z c)
    (e : Edge S x z) (i : Edge S y z) (o : z ∉ plane K x y)
    (s : Lift f (x+z) (a+c)) (v : Lift f (y+z) (b+c)) :
    Compatible f x a y b := by
  refine ⟨k,fun r d q p j w => ?_⟩
  let U := plane K x y ⊔ plane K z r
  letI : FiniteDimensional K V := Module.Finite.of_finite
  have size : finrank K U ≤ 4 :=
    (finrank_add_le_finrank_add_finrank _ _).trans
      ((Nat.add_le_add (plane_size K x y) (plane_size K z r)).trans (by decide))
  have mx : x ∈ U := Submodule.mem_sup_left (plane_L K _ _)
  have my : y ∈ U := Submodule.mem_sup_left (plane_R K _ _)
  have mz : z ∈ U := Submodule.mem_sup_right (plane_L K _ _)
  have mr : r ∈ U := Submodule.mem_sup_right (plane_R K _ _)
  rcases S.fresh U size with fresh|⟨high,near⟩
  case inr =>
    by_cases xy : Apart K x y
    · by_cases dep : r ∈ plane K x y
      · have nx : z ∉ plane K x r :=
          fun t => o (plane_le_of_both (plane_L K x y) dep t)
        have ny : z ∉ plane K y r :=
          fun t => o (plane_le_of_both (plane_R K x y) dep t)
        exact through h k l j e i q p (near z mz e.snd.good mr) (off_rotate nx q.apart)
          (off_rotate ny p.apart) s v w
      have edge : Edge S x y := ⟨e.fst,i.fst,near x mx h.source.good my,xy⟩
      exact h.triangle k j edge q p.rel dep (triangle_sum h k l e i edge o s v) w
    have my : y ∈ plane K x z := Submodule.mem_sup_left (not_not.mp xy)
    have nx : r ∉ plane K x z := by
      intro m
      have le : U ≤ plane K x z := sup_le (plane_le_of_both (plane_L K x z) my)
        (plane_le_of_both (plane_R K x z) m)
      exact high.not_ge ((Submodule.finrank_mono le).trans (plane_size K x z))
    exact through h k l j e i q p (near z mz e.snd.good mr) nx
      (fun m => nx (plane_le_of_both my (plane_R K x z) m)) s v w
  obtain ⟨t,m⟩ : ∃ t, Fresh S U t := fresh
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
  exact ⟨b,compare_choices h k l e i m.1 s t.swap⟩

theorem Compatible.sum (k : Compatible f x a y b) (h : Lift f x a) (xy : Edge S x y) :
    Lift f (x+y) (a+b) := by
  obtain ⟨t,m⟩ := S.aux (plane K x y) (plane_size K x y)
  have xt := m.edge xy.fst (plane_L K _ _)
  have yt := m.edge xy.snd (plane_R K _ _)
  obtain ⟨u,j,r⟩ := h.complete xt
  exact triangle_sum h k.1 j xt yt xy m.1 r (k.2 _ _ xt yt j r)

theorem compatible_sum (h : Lift f x a) (k : Compatible f x a y b)
    (l : Compatible f x a z c) (p : Compatible f x a (y+z) d) (e : Edge S y z) : d = b+c := by
  let U := plane K y z ⊔ K ∙ x
  have size : finrank K U ≤ 4 := (grow _ _).trans (by have := plane_size K y z; omega)
  have mx : x ∈ U := Submodule.mem_sup_right (mem_span_singleton_self _)
  have my : y ∈ U := Submodule.mem_sup_left (plane_L K _ _)
  have mz : z ∈ U := Submodule.mem_sup_left (plane_R K _ _)
  rcases S.fresh U size with fresh|⟨high,near⟩
  case inr =>
    letI : FiniteDimensional K V := Module.Finite.of_finite
    have o : x ∉ plane K y z := by
      intro m
      have le : U ≤ plane K y z := sup_le le_rfl ((span_singleton_le_iff_mem _ _).mpr m)
      exact high.not_ge ((Submodule.finrank_mono le).trans (plane_size K y z))
    have xy : Edge S x y := ⟨h.source,e.fst,near x mx h.source.good my,(off_line o).flip e.fst.nz⟩
    have xz : Edge S x z := ⟨h.source,e.snd,near x mx h.source.good mz,(off_second o).flip e.snd.nz⟩
    have xs : Edge S x (y+z) := ⟨h.source,e.sum,near x mx h.source.good (U.add_mem my mz),(off_sum o).flip e.sum.nz⟩
    have out := off_swap (off_rotate o e.apart)
    have s := k.sum h xy
    have u := l.sum h xz
    have w := h.triple k.1 l.1 xy xz e.rel out s u
    rw [add_assoc,add_assoc] at w
    exact h.unique xs.apart p.1 (p.sum h xs) (h.triangle k.1 l.1 xy xz e.rel out s u) w
  obtain ⟨t,m⟩ : ∃ t, Fresh S U t := fresh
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
