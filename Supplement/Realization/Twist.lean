import Supplement.Realization.Addition

/-!
# A single field automorphism on the cone

Two additive rules with proportional values have constant ratio
along each usable edge. A common neighbour identifies the ratios
even when the two vertices are proportional or nonperpendicular.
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

theorem uniform [Finite V] (S : Cone K V) (F H : V → W)
    (nz : ∀ x, Vertex S x → F x ≠ 0)
    (ind : ∀ x y, Edge S x y → Apart K (F x) (F y))
    (addF : ∀ x y, Edge S x y → F (x+y) = F x + F y)
    (addH : ∀ x y, Edge S x y → H (x+y) = H x + H y)
    (pt : ∀ x, Vertex S x → ∃ t : K, H x = t • F x) :
    ∃ t : K, ∀ x, Vertex S x → H x = t • F x := by
  have value (x : V) : ∃ t : K, Vertex S x → H x = t • F x := by
    by_cases v : Vertex S x
    · obtain ⟨t,h⟩ := pt _ v
      exact ⟨t,fun _ => h⟩
    exact ⟨0,fun u => (v u).elim⟩
  choose c hc using value
  have same (x y : V) (d : Edge S x y) : c x = c y := by
    have k := hc _ d.sum
    rw [addH _ _ d,addF _ _ d,hc _ d.fst,hc _ d.snd,smul_add] at k
    have t := (ind _ _ d).coeff (nz _ d.fst) k
    exact t.1.trans t.2.symm
  obtain ⟨x,m⟩ := S.vertex
  refine ⟨c x,fun y v => ?_⟩
  obtain ⟨z,r⟩ := S.aux (plane K x y) ((plane_size K x y).trans (by decide))
  rw [hc _ v,same _ _ (r.edge m (plane_L K _ _)),same _ _ (r.edge v (plane_R K _ _))]

variable [Finite V] (l : Lifted f)

theorem Lifted.scalar (t : K) :
    ∃ c : K, ∀ x, Vertex S x → l.F (t • x) = c • l.F x := by
  apply uniform S l.F (fun x => l.F (t • x)) (fun _ v => l.nz v)
    (fun _ _ e => (l.lifts e.fst).apart (l.lifts e.snd) e.apart) (fun _ _ e => l.sums e)
  · intro x y e
    rw [smul_add]
    by_cases n : t = 0
    · simp only [n,zero_smul,l.zero,zero_add]
    exact l.sums (e.scale n)
  intro x v
  by_cases n : t = 0
  · exact ⟨0,by rw [n,zero_smul,l.zero,zero_smul]⟩
  obtain ⟨a,_,e⟩ := (l.lifts (v.scale n)).same ((l.lifts v).shift n)
  exact ⟨a,e⟩

theorem Lifted.field [Finite K] :
    ∃ τ : K ≃+* K, ∀ t : K, ∀ x, S.P x → l.F (t • x) = τ t • l.F x := by
  choose σ hs using l.scalar
  obtain ⟨x,h⟩ := S.vertex
  have n {a b : K} (e : a • l.F x = b • l.F x) : a = b := smul_left_injective K (l.nz h) e
  have eq (a : K) (z : V) (u : S.P z) : l.F (a • z) = σ a • l.F z := by
    by_cases k : z = 0
    · rw [k,smul_zero,l.zero,smul_zero]
    exact hs a z ⟨u,k⟩
  let τ : K →+* K := {
    toFun := σ
    map_zero' := n (by rw [←hs _ _ h,zero_smul,zero_smul,l.zero])
    map_one' := n (by rw [←hs _ _ h,one_smul,one_smul])
    map_mul' a b := n (by
      rw [←hs _ _ h,mul_smul,mul_smul,←hs b _ h,eq a _ (S.scale h.good b)])
    map_add' a b := n (by
      rw [←hs _ _ h,add_smul,add_smul,←hs a _ h,←hs b _ h]
      exact l.on_line (S.scale h.good _) (S.scale h.good _)
        (S.flip ((S.near _).smul_mem _ (S.flip ((S.near _).smul_mem _ (S.self h.good)))))) }
  exact ⟨RingEquiv.ofBijective τ ⟨τ.injective,Finite.surjective_of_injective τ.injective⟩,eq⟩

end QIso.Supplement.Realization
