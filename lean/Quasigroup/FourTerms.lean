import Quasigroup.ChordProof

/-! Comparing sums of two letters. Compress two paths of length two,
then close the remaining two-edge circuit in a chart of size six. -/
set_option autoImplicit false
namespace QIso.Geometry
open Finset Term Walk
universe u
variable {A : Type u} [DecidableEq A] [Zero A] [InvolutiveNeg A]
    {P : Atlas A} {S : Finset A} {a b c d v w x y : A} {s : ℕ}

namespace Atlas
omit [Zero A] [InvolutiveNeg A] in
theorem six (a b c d v w : A) : ({a,b,c,d,v,w} : Finset A).card ≤ 6 := by
  exact (card_insert_le _ _).trans (Nat.add_le_add_right
    ((card_insert_le _ _).trans (Nat.add_le_add_right
      ((card_insert_le _ _).trans (Nat.add_le_add_right card_le_three _)) _)) _)

theorem recover_pair (P : Atlas A) (a c v w : A) :
    P.R.Has {pair a c v w,atom c,atom v,atom w} (atom a) := by
  let C := P.get _ (five a c v w 0)
  apply C.span _ _ (by simp [Uses]) (by simp [Uses])
  intro M h
  have e : C.f a = C.f c + (C.f v + C.f w) - value C.f (pair a c v w) := by
    simp only [value]
    abel
  change C.f a ∈ M
  rw [e]
  exact M.sub_mem (M.add_mem (h (atom c) (by simp))
    (M.add_mem (h (atom v) (by simp)) (h (atom w) (by simp)))) (h (pair a c v w) (by simp))

theorem close_four (fresh : ¬P.points.Has S a) (hc : c ∈ S)
    (hv : v ∈ S) (hw : w ∈ S) (hx : x ∈ S) (hy : y ∈ S) :
    P.R.r {pair a c v w,pair c a x y} = P.R.r {four v w x y} + 1 := by
  let C := P.get _ (six a c v w x y)
  have plus : value C.f (pair a c v w) + value C.f (pair c a x y) =
      value C.f (four v w x y) := by
    simp only [value]
    abel
  obtain ⟨e,f⟩ := C.combine (by simp [Uses]) (by simp [Uses]) (by simp [Uses]) plus
  have supp : ∀ t ∈ ({four v w x y} : Finset (Term A)), Uses S t := by
    simpa using (show Uses S (four v w x y) from ⟨hv,hw,hx,hy⟩)
  apply P.R.splice ∅ _ _ _ _ _ subset_union_left (P.away fresh supp) _ e f
  apply (P.recover_pair a c v w).up
  exact insert_subset (mem_insert_self _ _) (insert_subset
    (mem_insert_of_mem (mem_union_right _ (mem_image_of_mem _ hc))) (insert_subset
    (mem_insert_of_mem (mem_union_right _ (mem_image_of_mem _ hv)))
    (singleton_subset_iff.mpr (mem_insert_of_mem (mem_union_right _ (mem_image_of_mem _ hw))))))

end Atlas

namespace Walk
theorem four_rank (g : Good P [(a,v),(b,w),(c,x),(d,y)]) :
    P.R.r (cycle [(a,v),(b,w),(c,x),(d,y)]) = P.R.r {four v w x y} + 3 := by
  rw [splice g]
  simp only [entry,walk]
  simp only [Good,verts_cons,letters_cons,List.toFinset_cons,verts_nil,letters_nil,
    List.toFinset_nil] at g
  have fa := g.first
  have fd := (g.perm (show [a,b,c,d].Perm [d,a,b,c] from
    List.perm_middle (l₁ := [a,b,c]) (l₂ := []))).first
  simp only [List.toFinset_cons,List.toFinset_nil] at fa fd
  rw [insert_comm (pair a c v w) (edge c d x),insert_comm (pair a c v w) (edge d a y),
    P.splice fd (by simp) (by simp) (by simp) (by simp) (by simp [Uses]),
    insert_comm (pair c a x y) (pair a c v w),
    show insert (pair c a x y) (∅ : Finset (Term A)) = {pair c a x y} from rfl,
    Atlas.close_four fa (by simp) (by simp) (by simp) (by simp) (by simp)]

theorem four_dep (g : Good P [(a,v),(b,w),(c,x),(d,y)]) :
    Dep P [(a,v),(b,w),(c,x),(d,y)] ↔ P.R.r {four v w x y} = 0 := by
  rw [Dep,four_rank g]
  simp
  omega

end Walk

namespace Atlas
theorem test_four (room : P.Room s) (hs : 0 < s) (v w x y : A) :
    P.Z (({v}+{w}) + ({x}+{y})) ↔ P.R.r {four v w x y} = 0 := by
  obtain ⟨l,g,h⟩ := lift_list room [v,w,x,y] (by simp; omega)
  rcases l with _|⟨⟨a,r⟩,_|⟨⟨b,t⟩,_|⟨⟨c,u⟩,_|⟨⟨d,q⟩,_|⟨z,l⟩⟩⟩⟩⟩
  · cases h
  · cases h
  · cases h
  · cases h
  · simp only [letters_cons,List.cons.injEq] at h
    obtain ⟨rfl,rfl,rfl,rfl,_⟩ := h
    have eq : word [(a,r),(b,t),(c,u),(d,q)] = ({r}+{t}) + ({u}+{q}) := by
      simp only [word_cons,word_nil,_root_.add_zero,add_assoc]
    rw [← eq,test_at room (by simp; omega) g,four_dep g]
  · cases h

theorem pair_eq (room : P.Room s) (hs : 0 < s)
    (C : Chart P.R P.plus S) (hv : v ∈ S) (hw : w ∈ S)
    (hx : x ∈ S) (hy : y ∈ S) (hx' : -x ∈ S) (hy' : -y ∈ S) :
    (toTest room hs).Same ({v}+{w}) ({x}+{y}) ↔ C.f v + C.f w = C.f x + C.f y := by
  rw [Test.Same,opp_add,opp_singleton,opp_singleton]
  change P.Z _ ↔ _
  rw [test_four room hs,C.null _ (show Uses S (four v w (-x) (-y)) from ⟨hv,hw,hx',hy'⟩),
    value,C.neg x hx hx',C.neg y hy hy',add_comm (-(C.f x)),← neg_add_rev,← sub_eq_add_neg,
    sub_eq_zero]

end Atlas
end QIso.Geometry
