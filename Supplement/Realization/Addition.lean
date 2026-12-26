import Supplement.Realization.Consistency

/-!
# A lift additive on each available line

To include dependent pairs and sums equal to zero, translate the
pair by a vector outside its span and then cancel its image.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Realization
open Module Submodule Polar Isometry Recognition
universe u v
variable {K V W : Type v} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]

structure Lifted {S : Cone K V} {T : Cone K W} (f : JoinMap S T) where
  F : V → W
  zero : F 0 = 0
  lifts : ∀ {x}, Vertex S x → Lift f x (F x)
  sums : ∀ {x y}, Edge S x y → F (x+y) = F x + F y

variable {S : Cone K V} {T : Cone K W} {f : JoinMap S T}
  {x y z : V} {a b c : W}

theorem Cone.vertex (S : Cone K V) : ∃ x, Vertex S x := by
  obtain ⟨x,t⟩ := S.aux ⊥ (by rw [finrank_bot]; omega)
  exact ⟨x,t.vertex⟩

theorem JoinMap.normalize [Finite V] (f : JoinMap S T) : Nonempty (Lifted f) := by
  obtain ⟨x,v⟩ := S.vertex
  obtain ⟨a,h⟩ := f.lift v
  have choose (y : V) : ∃ b : W, (y = 0 → b = 0) ∧ (Vertex S y → Compatible f x a y b) := by
    by_cases w : Vertex S y
    · obtain ⟨b,t⟩ := lift_at h w
      exact ⟨b,fun e => (w.nz e).elim,fun _ => t⟩
    exact ⟨0,fun _ => rfl,fun k => (w k).elim⟩
  choose F z u using choose
  exact ⟨⟨F,z _ rfl,fun {_} k => (u _ k).1,
    fun {_ _} e => compatible_sum h (u _ e.fst) (u _ e.snd) (u _ e.sum) e⟩⟩

theorem disjoint_sum (n : z ∉ plane K x y) (k : y ≠ 0) : Apart K (z+x) y := by
  have h : Apart K y (z+x) := by
    intro r
    have t : z+x ∈ plane K x y := Submodule.mem_sup_right r
    exact n (by simpa only [add_sub_cancel_right] using (plane K x y).sub_mem t (plane_L K _ _))
  exact h.flip k

variable (l : Lifted f)

theorem Lifted.nz (u : Vertex S x) : l.F x ≠ 0 := (l.lifts u).na

theorem Lifted.on_line [Finite V] (u : S.P x) (v : S.P y) (m : y ∈ S.near x) :
    l.F (x+y) = l.F x + l.F y := by
  by_cases a : x = 0
  · rw [a,l.zero,zero_add,zero_add]
  by_cases b : y = 0
  · rw [b,l.zero,add_zero,add_zero]
  obtain ⟨z,r⟩ := S.aux (plane K x y) ((plane_size K x y).trans (by decide))
  have mx := plane_L K x y
  have my := plane_R K x y
  have e := (r.edge ⟨u,a⟩ mx).flip
  have k : Edge S (z+x) y := ⟨e.sum,⟨v,b⟩,
    S.flip ((S.near y).add_mem (S.flip (r.2.2 my)) (S.flip m)),disjoint_sum r.1 b⟩
  have t : l.F (z+(x+y)) = l.F z + l.F (x+y) := by
    by_cases h : x+y = 0
    · rw [h,l.zero,add_zero,add_zero]
    exact l.sums (r.edge ⟨S.add u v m,h⟩ ((plane K x y).add_mem mx my)).flip
  apply add_left_cancel (a := l.F z)
  rw [←t,←add_assoc,l.sums k,l.sums e,add_assoc]

end QIso.Supplement.Realization
