import Supplement.Realization.Lift

/-!
# Compatibility on a triangle

Once the lift of the first vector is fixed, the requirement on the
sum fixes the second lift uniquely. For three independent vectors
the two prescribed sums force the third one and the total sum.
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

theorem Lift.swap (r : Lift f (x+y) (a+b)) : Lift f (y+x) (b+a) := by
  rwa [add_comm y x,add_comm b a]

theorem Lift.complete (h : Lift f x a) (e : Edge S x y) :
    ∃ b, Lift f y b ∧ Lift f (x+y) (a+b) := by
  obtain ⟨b,k⟩ := f.lift e.snd
  obtain ⟨c,l⟩ := f.lift e.sum
  have v := (h.join k l).mp ((plane K x y).add_mem (plane_L K _ _) (plane_R K _ _))
  obtain ⟨i,j,q⟩ := coords v
  have ni : i ≠ 0 := by
    intro n
    rw [n,zero_smul,zero_add] at q
    have t := k.apart l (show Apart K y (x+y) by rw [add_comm]; exact e.flip.apart.add)
    exact t (mem_span_singleton.mpr ⟨_,q⟩)
  have nj : j ≠ 0 := by
    intro n
    rw [n,zero_smul,add_zero] at q
    exact h.apart l e.apart.add (mem_span_singleton.mpr ⟨_,q⟩)
  refine ⟨_,k.rescale (mul_ne_zero (inv_ne_zero ni) nj),?_⟩
  have u := l.rescale (inv_ne_zero ni)
  rwa [←q,smul_add,inv_smul_smul₀ ni,smul_smul] at u

theorem Lift.unique (d : Apart K x y) (h : Lift f x a)
    (k : Lift f y b) (s : Lift f (x+y) (a+b))
    (l : Lift f y c) (t : Lift f (x+y) (a+c)) : b = c := by
  obtain ⟨i,_,r⟩ := k.same l
  obtain ⟨j,_,u⟩ := s.same t
  rw [r,smul_add] at u
  have e := (h.apart l d).coeff h.na
    (show (1 : K) • a + i • c = j • a + j • c by rw [one_smul,u])
  rw [r,e.2,←e.1,one_smul]

theorem Edge.next (e : Edge S x y) (l : Edge S x z)
    (m : z ∈ S.near y) (d : z ∉ plane K x y) : Edge S (x+y) z :=
  ⟨e.sum,l.snd,S.flip ((S.near z).add_mem (S.flip l.rel) (S.flip m)),off_sum d⟩

theorem triple_coeff (n : a ≠ 0) (i : Apart K a b) (d : c ∉ plane K a b)
    {t : K} (m : a+b+t•c ∈ plane K (a+c) b) : t = 1 := by
  obtain ⟨j,k,r⟩ := coords m
  have e : a+b+t•c = (j•a+k•b)+j•c := by
    rw [←r,smul_add]
    abel
  have u := split_coeff d ((plane K a b).add_mem (plane_L K _ _) (plane_R K _ _))
    (in_plane j k a b) e
  have v := i.coeff n
    (show (1 : K) • a + (1 : K) • b = j • a + k • b by rw [one_smul,one_smul,u.2])
  exact u.1.trans v.1.symm

theorem Lift.triple (h : Lift f x a) (k : Lift f y b) (l : Lift f z c)
    (e : Edge S x y) (r : Edge S x z) (m : z ∈ S.near y) (d : z ∉ plane K x y)
    (s : Lift f (x+y) (a+b)) (t : Lift f (x+z) (a+c)) :
    Lift f (x+y+z) (a+b+c) := by
  obtain ⟨w,p,q⟩ := s.complete (e.next r m d)
  have v : x+y+z ∈ plane K (x+z) y := by
    rw [add_right_comm]
    exact (plane K _ _).add_mem (plane_L K _ _) (plane_R K _ _)
  have u := (t.join k q).mp v
  obtain ⟨i,_,iw⟩ := p.same l
  rw [iw] at u
  have b := triple_coeff h.na (h.apart k e.apart) (h.off k l d) u
  rwa [iw,b,one_smul] at q

theorem Lift.triangle (h : Lift f x a) (k : Lift f y b) (l : Lift f z c)
    (e : Edge S x y) (r : Edge S x z) (m : z ∈ S.near y) (d : z ∉ plane K x y)
    (s : Lift f (x+y) (a+b)) (t : Lift f (x+z) (a+c)) : Lift f (y+z) (b+c) := by
  have u := h.triple k l e r m d s t
  rw [add_assoc,add_assoc] at u
  have yz : Edge S y z := ⟨e.snd,r.snd,m,off_second d⟩
  have n := off_first d e.apart e.fst.nz
  have v : Edge S x (y+z) :=
    ⟨e.fst,yz.sum,(S.near x).add_mem e.rel r.rel,(off_sum n).flip yz.sum.nz⟩
  obtain ⟨w,p,q⟩ := h.complete v
  have b1 := (k.join l p).mp ((plane K y z).add_mem (plane_L K _ _) (plane_R K _ _))
  have b2 := (plane K b c).add_mem (plane_L K _ _) (plane_R K _ _)
  obtain ⟨j,_,t⟩ := q.same u
  have eq : w+(1 : K)•a = j•(b+c)+j•a := by
    rw [one_smul,add_comm w,t,smul_add,add_comm (j•a)]
  have v := split_coeff (k.off l h n) b1 ((plane K _ _).smul_mem j b2) eq
  have k := v.2
  rw [←v.1,one_smul] at k
  exact k ▸ p

end QIso.Supplement.Realization
