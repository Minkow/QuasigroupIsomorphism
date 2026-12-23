import Supplement.QuadraticSplit

/-!
# The anisotropic remainder has dimension at most two

In characteristic two a square root suffices on a perpendicular pair.
In odd characteristic a third perpendicular vector and two squares suffice.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Quadratic
open Module Sesqui Polar
universe u
variable {K V : Type u} [Field K] [AddCommGroup V] [Module K V]
  {O : Model K V}

theorem perpendicular [FiniteDimensional K V] (d : 3 ≤ finrank K V)
    (x : V) : ∃ y : V, O.B x y = 0 ∧ ∀ a : K, a • x + y ≠ 0 := by
  let f := O.B.right x
  let g := LinearMap.toSpanSingleton K V x
  have h : ¬LinearMap.ker f ≤ LinearMap.range g := by
    intro s
    have b := Submodule.finrank_mono s
    have a := (LinearMap.range f).finrank_le
    have t := g.finrank_range_le
    have k := f.finrank_range_add_finrank_ker
    rw [finrank_self] at a t
    omega
  obtain ⟨y,t,l⟩ := Set.not_subset.mp
    (show ¬(LinearMap.ker f : Set V) ⊆ LinearMap.range g from h)
  refine ⟨y,LinearMap.mem_ker.mp t,fun a e => l ⟨-a,?_⟩⟩
  change (-a) • x = y
  rw [neg_smul]
  exact (eq_neg_of_add_eq_zero_right e).symm

theorem third [FiniteDimensional K V] (d : 3 ≤ finrank K V)
    (x y : V) : ∃ z : V, z ≠ 0 ∧ O.B x z = 0 ∧ O.B y z = 0 := by
  let f := (O.B.right x).prod (O.B.right y)
  have h := f.finrank_range_add_finrank_ker
  have e := (LinearMap.range f).finrank_le
  rw [finrank_prod,finrank_self] at e
  letI := finrank_pos_iff.mp (show 0 < finrank K (LinearMap.ker f) by omega)
  obtain ⟨z,hz⟩ := exists_ne (0 : LinearMap.ker f)
  have t := LinearMap.mem_ker.mp z.property
  exact ⟨z,fun h => hz (Subtype.ext h),congrArg Prod.fst t,congrArg Prod.snd t⟩

theorem square_root [Finite K] (h : (2 : K) = 0) (c : K) : ∃ t, t*t = c := by
  apply Finite.surjective_of_injective (f := fun t : K => t*t) _ c
  intro x y e
  rcases mul_self_eq_mul_self_iff.mp e with r | r
  · exact r
  exact r.trans (neg_eq_iff_add_eq_zero.mpr (by rw [←two_mul,h,zero_mul]))

theorem small [Finite K] [Finite V] (m : O.marked = true) (a : Anisotropic O) :
    finrank K V ≤ 2 := by
  by_contra! d
  letI : FiniteDimensional K V := Module.Finite.of_finite
  letI := finrank_pos_iff.mp (show 0 < finrank K V by omega)
  obtain ⟨x,hx⟩ := exists_ne (0 : V)
  obtain ⟨y,xy,s⟩ := perpendicular (O := O) d x
  have hy : y ≠ 0 := by simpa using s 0
  have u := a x hx
  have v := a y hy
  by_cases h : (2 : K) = 0
  · obtain ⟨k,b⟩ := square_root h (-O.q y / O.q x)
    apply a _ (s k)
    rw [(data m).polar,(data m).homogeneous,O.B.scale_left,xy,mul_zero,add_zero,
      b,div_mul_cancel₀ _ u,neg_add_cancel]
  obtain ⟨z,nz,xz,yz⟩ := third (O := O) d x y
  obtain ⟨k,l,t⟩ := squares u v (O.q z)
  have q := O.join xy xz yz ((O.extra m).1.identity k) ((O.extra m).1.identity l)
  simp only [Model.N,m,if_true] at q
  apply a _ _ (q.trans t)
  intro e
  have f := congrArg (O.B z) e
  rw [O.B.add,O.B.add,O.B.scale,O.B.scale,O.B.flip_zero xz,O.B.flip_zero yz,
    mul_zero,mul_zero,add_zero,zero_add,O.self m,O.B.zero_right] at f
  exact a z nz ((mul_eq_zero.mp f).resolve_left h)

end QIso.Supplement.Quadratic
