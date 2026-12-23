import Quasigroup.GreedyGraph

/-! Insert an input and a proposed value. Enumerating the multiples of their pair in one cyclic interval gives the full enlarged graph. -/
set_option autoImplicit false
namespace QIso.Fourier.Greedy
open Finset
universe u v w t
variable {A : Type u} [AddCommGroup A] {n : ℕ} [NeZero n]
variable {R : Rows A n} (V : Good R)
variable [DecidableEq A] (x : A) (a : ZMod n)

def join (R : Rows A n) (x : A) (a : ZMod n) : Rows A n :=
  univ.biUnion fun t : ZMod n => R.image (fun y => y + t.val • (x,a))

theorem work :
    (join R x a).card ≤ n*R.card := by
  have v := card_biUnion_le_card_mul univ (fun t : ZMod n =>
    R.image (fun y => y + t.val • (x,a))) R.card (fun _ _ => card_image_le)
  rwa [card_univ,ZMod.card] at v

variable [Module (ZMod n) A]

theorem joins (u : A × ZMod n) : u ∈ join R x a ↔
    ∃ t : ZMod n, ∃ v ∈ R, v + t • (x,a) = u := by
  simp only [join,mem_biUnion,mem_univ,true_and,mem_image,
    ← Nat.cast_smul_eq_nsmul (ZMod n),ZMod.natCast_zmod_val]

theorem extends_rows : R ⊆ join R x a := by
  intro v h
  exact (joins x a _).mpr ⟨0,v,h,by rw [zero_smul,add_zero]⟩

theorem new_row (h : Closed R) : (x,a) ∈ join R x a :=
  (joins x a _).mpr ⟨1,0,h.zero,by rw [one_smul,zero_add]⟩

theorem enlarge (h : Closed R) : Closed (join R x a) := by
  refine ⟨extends_rows x a h.zero,?_,?_⟩
  · intro u y v z
    obtain ⟨t,i,b,rfl⟩ := (joins x a _).mp y
    obtain ⟨s,j,c,rfl⟩ := (joins x a _).mp z
    exact (joins x a _).mpr ⟨t+s,_,h.add _ b _ c,by rw [add_smul]; abel⟩
  intro u y
  obtain ⟨t,i,b,rfl⟩ := (joins x a _).mp y
  exact (joins x a _).mpr ⟨-t,_,h.neg _ b,by rw [neg_smul]; abel⟩

end QIso.Fourier.Greedy

