import Quasigroup.ChordProof

/-! Rank transport on the actual lists used by the cycle test. -/
set_option autoImplicit false
namespace QIso.Geometry
open Finset Walk Term
universe u v
variable {A : Type u} {B : Type v}

def Term.rename (e : A → B) : Term A → Term B
  | atom x => atom (e x)
  | edge a b x => edge (e a) (e b) (e x)
  | pair a b x y => pair (e a) (e b) (e x) (e y)
  | four a b x y => four (e a) (e b) (e x) (e y)

namespace Walk
variable (e : A → B)

def relabel (l : List (A × A)) := l.map (Prod.map e e)

theorem relabel_letters (l : List (A × A)) : letters (relabel e l) = (letters l).map e := by
  simp only [letters,relabel,List.map_map]
  rfl

theorem relabel_verts (l : List (A × A)) : verts (relabel e l) = (verts l).map e := by
  simp only [verts,relabel,List.map_map]
  rfl

theorem relabel_word (l : List (A × A)) : word (relabel e l) = (word l).map e := by
  rw [word,relabel_letters]
  rfl

theorem relabel_entry (l : List (A × A)) (b : A) :
    entry (relabel e l) (e b) = e (entry l b) := by cases l <;> rfl

variable [DecidableEq A] [DecidableEq B]

theorem relabel_walk (l : List (A × A)) (b : A) :
    walk (relabel e l) (e b) = (walk l b).image (rename e) := by
  induction l with
  | nil => simp [relabel,walk]
  | cons x l ih =>
    obtain ⟨a,v⟩ := x
    change walk ((e a,e v)::relabel e l) (e b) = _
    rw [walk,relabel_entry,ih,walk,image_insert]
    rfl

variable [Zero A] [Zero B] [InvolutiveNeg A] [InvolutiveNeg B] {P : Atlas A} {Q : Atlas B}
    (rank : ∀ T, P.R.r T = Q.R.r (T.image (rename e)))

include rank

theorem relabel_rank (S : Finset A) : P.points.r S = Q.points.r (S.image e) := by
  change P.R.r (S.image atom) = Q.R.r ((S.image e).image atom)
  rw [rank,image_image,image_image]
  rfl

theorem relabel_good {l : List (A × A)} (h : Good P l) : Good Q (relabel e l) := by
  have toSet (x : List A) : (x.map e).toFinset = x.toFinset.image e := by ext; simp
  simp only [Good,Rank.Adds,relabel_verts,relabel_letters,toSet,
    ← image_union,List.length_map,← relabel_rank e rank] at *
  exact h

theorem relabel_dep (zero : e 0 = 0) (l : List (A × A)) :
    Dep P l ↔ Dep Q (relabel e l) := by
  have h : cycle (relabel e l) = (cycle l).image (rename e) := by
    unfold cycle
    rw [← zero,relabel_entry,relabel_walk]
  rw [Dep,Dep,h,← rank]
  simp [relabel]

theorem relabel_test {s : ℕ} (zero : e 0 = 0) (room : P.Room s) (target : Q.Room s)
    (x : Multiset A) (fit : x.card ≤ 100*s) : P.Z x ↔ Q.Z (x.map e) := by
  obtain ⟨l,g,hl⟩ := lift_list room x.toList (by simpa using fit)
  have eq : word l = x := by rw [word,hl,Multiset.coe_toList]
  have h : l.length ≤ 100*s := by rwa [← eq,word_card] at fit
  rw [← eq,← relabel_word,Atlas.test_at room h g,
    Atlas.test_at target (by simpa [relabel] using h) (relabel_good e rank g)]
  exact relabel_dep e rank zero l

end Walk
end QIso.Geometry
