import Supplement.Realization.Combinations

/-!
# A common domain for ordinary and singular points

A line is usable when its two generating vectors are related. In
the polar case this means perpendicularity. The ordinary case allows
all joins. Thus independent triples can be used directly if no
auxiliary direction outside their span is available.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Realization
open Module Submodule Polar Isometry Recognition
universe u v
variable {K V W : Type v} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]

structure Cone (K V : Type v) [Field K] [AddCommGroup V] [Module K V] where
  P : V → Prop
  near : V → Submodule K V
  zero : P 0
  scale : ∀ {x}, P x → ∀ a : K, P (a • x)
  add : ∀ {x y}, P x → P y → y ∈ near x → P (x+y)
  self : ∀ {x}, P x → x ∈ near x
  flip : ∀ {x y}, y ∈ near x → x ∈ near y
  fresh : ∀ U : Submodule K V, finrank K U ≤ 4 →
    (∃ z ∉ U, P z ∧ U ≤ near z) ∨ (2 < finrank K U ∧ ∀ x ∈ U, P x → U ≤ near x)

def ordinary (K V : Type v) [Field K] [AddCommGroup V] [Module K V] [Finite V]
    (hi : 2 < finrank K V) : Cone K V where
  P _ := True
  near _ := ⊤
  zero := trivial
  scale _ _ := trivial
  add _ _ _ := trivial
  self _ := trivial
  flip _ := trivial
  fresh U d := by
    by_cases h : 2 < finrank K U
    · exact Or.inr ⟨h,fun _ _ _ _ _ => trivial⟩
    obtain ⟨x,n⟩ := outside (U := U) (by omega)
    exact Or.inl ⟨x,n,trivial,le_top⟩

def polar [Finite K] [Finite V] (O : Model K V) (hi : 9 ≤ finrank K V) : Cone K V where
  P := Singular O
  near x := LinearMap.ker (O.B.right x)
  zero := origin O
  scale h a := h.scale a
  add h k m := h.add k m
  self h := h.1
  flip m := O.B.flip_zero m
  fresh U d := by
    by_cases k : finrank K U ≤ 3
    · obtain ⟨x,h⟩ := extend_singular hi O U k
      exact Or.inl ⟨x,h.out,h.good,fun _ m => h.orth _ m⟩
    by_cases l : ∀ x ∈ U, Singular O x → ∀ y ∈ U, O.B x y = 0
    · exact Or.inr ⟨by omega,fun x hx e y hy => l x hx e y hy⟩
    push Not at l
    obtain ⟨x,m,s,y,r,b⟩ := l
    have a := radical_bound O.B U m r s.1 b
    obtain ⟨P,p,q⟩ := spare_of_radical O U (by omega)
    exact Or.inl ⟨P.u,fun n => one_ne_zero (P.vu.symm.trans (q _ n)),⟨P.uu,P.qu⟩,p⟩

abbrev Lines (S : Cone K V) := Point K S.P

structure Vertex (S : Cone K V) (x : V) : Prop where
  good : S.P x
  nz : x ≠ 0

structure Edge (S : Cone K V) (x y : V) : Prop where
  fst : Vertex S x
  snd : Vertex S y
  rel : y ∈ S.near x
  apart : Apart K x y

variable {S : Cone K V} {x y z : V}

theorem Edge.flip (h : Edge S x y) : Edge S y x :=
  ⟨h.snd,h.fst,S.flip h.rel,h.apart.flip h.fst.nz⟩

theorem Edge.sum (h : Edge S x y) : Vertex S (x+y) :=
  ⟨S.add h.fst.good h.snd.good h.rel,h.apart.add.nz⟩

theorem Vertex.scale (h : Vertex S x) {a : K} (n : a ≠ 0) : Vertex S (a • x) :=
  ⟨S.scale h.good a,smul_ne_zero n h.nz⟩

theorem Edge.scale (h : Edge S x y) {a : K} (n : a ≠ 0) : Edge S (a • x) (a • y) :=
  ⟨h.fst.scale n,h.snd.scale n,S.flip ((S.near _).smul_mem a
    (S.flip ((S.near _).smul_mem a h.rel))),out_scale (scale_out h.apart a) n⟩

def Fresh (S : Cone K V) (U : Submodule K V) (z : V) :=
  z ∉ U ∧ S.P z ∧ U ≤ S.near z

theorem Fresh.vertex {U : Submodule K V} (h : Fresh S U z) : Vertex S z :=
  ⟨h.2.1,fun e => h.1 (e.symm ▸ U.zero_mem)⟩

theorem Fresh.edge {U : Submodule K V} (h : Fresh S U z) (v : Vertex S x) (m : x ∈ U) :
    Edge S x z :=
  ⟨v,h.vertex,S.flip (h.2.2 m),fun e => h.1 (((span_singleton_le_iff_mem x U).mpr m) e)⟩

theorem Cone.aux (S : Cone K V) (U : Submodule K V) (d : finrank K U ≤ 2) :
    ∃ z, Fresh S U z :=
  (S.fresh U (by omega)).resolve_right fun h => h.1.not_ge d

end QIso.Supplement.Realization
