import Quasigroup.FramePacket

/-! Negation and prime-field digits on the original alphabet. A single
witness patch proves a ternary sum on every patch containing the three
letters, even if some of the three are zero. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Projective
open Geometry Geometry.Rank Finset
universe u
variable {X : Type u} [DecidableEq X] {B : Frame X} {S : Finset X} {l : B.Label}
    {F G : Patch B}

namespace Patch

theorem Placed.scaled {v : F.V} (h : F.Placed l v) (hs : B.In S l) (k : F.K) :
    B.In S (F.encode (k • v)) := by
  by_cases z : k • v = 0
  · rw [z,(Placed.zero F).encode_eq]
    trivial
  rcases l with _|⟨d,m⟩
  · exact (z (by rw [show v = 0 from h,smul_zero])).elim
  exact (h.1.transport ⟨k,rfl⟩ z).label_in hs

theorem Lift.of_eval (h : B.In F.area l) (q : B.In G.area l) :
    F.Lift G (F.eval l) (G.eval l) := ⟨l,F.eval_placed h,G.eval_placed q⟩

theorem Lift.place_right {x : F.V} {y : G.V} (h : F.Lift G x y) (p : F.Placed l x) :
    G.Placed l y := by
  obtain ⟨m,a,b⟩ := h
  rwa [p.same_label a]

end Patch
namespace World
variable {W : World B} {a b c : W.Letter}

def read (F : Patch B) (v : W.Letter) := F.eval v.val

theorem read_zero (F : Patch B) (W : World B) : read F (0 : W.Letter) = 0 := F.eval_zero

theorem read_inj (ha : B.In F.area a.val) (hb : B.In F.area b.val)
    (eq : read F a = read F b) : a = b := by
  have h := F.eval_placed ha
  unfold read at eq
  rw [eq] at h
  exact Letter.ext (h.same_label (F.eval_placed hb))

def plus (a b c : W.Letter) : Prop :=
  ∃ F : Patch B, B.In F.area a.val ∧ B.In F.area b.val ∧ B.In F.area c.val ∧
    read F a + read F b = read F c

theorem read_plus (ha : B.In F.area a.val) (hb : B.In F.area b.val) (hc : B.In F.area c.val)
    (h : plus a b c) : read F a + read F b = read F c := by
  obtain ⟨G,hx,hy,hz,e⟩ := h
  have p := Patch.Lift.of_eval hz hc
  unfold read at e
  rw [← e] at p
  exact (Patch.Lift.of_eval hx ha).compare (Patch.Lift.of_eval hy hb) p

namespace Letter

def opposite (a : W.Letter) : W.Letter :=
  let F := a.present.choose
  ⟨F.encode (-read F a),by
    simpa [read] using (F.eval_placed a.present.choose_spec).scaled a.inside (-1)⟩

theorem opposite_placed (h : B.In F.area a.val) : F.Placed a.opposite.val (-read F a) :=
  (Patch.Lift.of_eval a.present.choose_spec h).neg.place_right (Patch.encode_placed _ _)

instance : InvolutiveNeg W.Letter where
  neg := opposite
  neg_neg a := by
    obtain ⟨F,h⟩ := a.present
    have p := opposite_placed h
    have q := opposite_placed (a := a.opposite) p.inside
    unfold read at q
    rw [p.eval_eq,neg_neg] at q
    exact Letter.ext (q.same_label (F.eval_placed h))

theorem neg_placed (h : B.In F.area a.val) : F.Placed (-a).val (-read F a) :=
  opposite_placed h

theorem read_neg (h : B.In F.area a.val) : read F (-a) = -read F a :=
  (neg_placed h).eval_eq

def times (n : ℕ) (a : W.Letter) : W.Letter :=
  let F := a.present.choose
  ⟨F.encode (n • read F a),by
    simpa [read,Nat.cast_smul_eq_nsmul] using
      (F.eval_placed a.present.choose_spec).scaled a.inside n⟩

theorem times_placed (n : ℕ) (h : B.In F.area a.val) :
    F.Placed (times n a).val (n • read F a) :=
  ((Patch.Lift.of_eval a.present.choose_spec h).nsmul n).place_right (Patch.encode_placed _ _)

theorem times_zero (a : W.Letter) : times 0 a = 0 := by
  obtain ⟨F,h⟩ := a.present
  exact Letter.ext ((times_placed 0 h).zero_iff.mp (zero_smul _ _))

theorem times_one (a : W.Letter) : times 1 a = a := by
  obtain ⟨F,h⟩ := a.present
  have p := times_placed 1 h
  rw [one_smul] at p
  exact Letter.ext (p.same_label (F.eval_placed h))

theorem times_add [Fintype X] {p : ℕ} (hp : p.Prime) (dvd : p ∣ B.q)
    (x y : ZMod p) (a : W.Letter) : plus (times x.val a) (times y.val a) (times (x+y).val a) := by
  obtain ⟨F,h⟩ := a.present
  have mark := fun n => times_placed n h
  refine ⟨F,(mark _).inside,(mark _).inside,(mark _).inside,?_⟩
  unfold read
  rw [(mark _).eval_eq,(mark _).eval_eq,(mark _).eval_eq]
  exact F.add_digits hp dvd _ _ _

end Letter
end World
end QIso.Projective
