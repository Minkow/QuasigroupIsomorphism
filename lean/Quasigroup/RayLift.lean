import Quasigroup.VectorLabel

/-! A lifted pair has the same oriented label. Raise the affine
origin to a common fresh direction by the same two intersections. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Projective.Patch
open Geometry Geometry.Rank Finset
universe u
variable {X : Type u} [DecidableEq X] {B : Frame X} {F G : Patch B}
    {x y t : F.V} {x' y' t' : G.V} {d e w : X}

def Lift (F G : Patch B) (x : F.V) (y : G.V) :=
  ∃ l, F.Placed l x ∧ G.Placed l y

namespace Lift

theorem zero (F G : Patch B) : F.Lift G 0 0 := ⟨none,rfl,rfl⟩

theorem swap (h : F.Lift G x x') : G.Lift F x' x := by
  obtain ⟨l,p,q⟩ := h
  exact ⟨l,q,p⟩

theorem unique (h : F.Lift G x x') (g : F.Lift G x y') : x' = y' := by
  obtain ⟨l,p,q⟩ := h
  obtain ⟨m,a,b⟩ := g
  have eq := p.same_label a
  subst l
  exact q.unique b

theorem read (h : F.Lift G x x') (hx : F.Ray d x) :
    G.Ray d x' ∧ F.Shared G (F.reference d+x) (G.reference d+x') := by
  obtain ⟨l,p,q⟩ := h
  obtain ⟨m,rfl⟩ := p.direction hx
  exact ⟨q.1,m.val,p.2,q.2⟩

theorem marked (h : F.Lift G x x') (hx : F.Ray d x) (ne : d ≠ B.a) :
    F.Shared G (F.f B.a+x) (G.f B.a+x') := by
  simpa only [reference,if_neg ne] using (h.read hx).2

theorem encode (h : F.Lift G x x') : F.encode x = G.encode x' := by
  obtain ⟨l,p,q⟩ := h
  exact p.encode_eq.trans q.encode_eq.symm

theorem make (hx : F.Ray d x) (hd : d ∈ G.area) : ∃ x', F.Lift G x x' :=
  ⟨_,F.encode x,F.encode_placed _,G.eval_placed (hx.label_in hd)⟩

theorem common (F G : Patch B) (hw : w ∈ B.fixed) :
    ∃ u v, F.Ray w u ∧ G.Ray w v ∧ F.Lift G u v := by
  have hu := F.given (F.frame hw)
  obtain ⟨v,g⟩ := make hu (G.frame hw)
  exact ⟨_,v,hu,(g.read hu).1,g⟩

theorem along_b (ht : F.Ray w t) (h : F.Lift G t t') (fresh : ¬B.N.Has {B.a,B.b} w) :
    F.Shared G (F.second+t) (G.second+t') := by
  have ne : w ≠ B.a := fun e => fresh (B.N.member (by simp [e]))
  have nb : B.b ≠ w := fun e => fresh (B.N.member (by simp [e]))
  have out : ¬B.N.Has {B.b,w} B.a := by
    have e := (show B.N.Triangle ∅ B.a B.b w from ⟨B.refMark.endpoints,fresh⟩).rotate.apex
    rwa [insert_comm] at e
  exact (Shared.affine_sum F.origin G.origin F.baseline.1 G.baseline.1 ht (h.read ht).1 nb out
    ⟨B.c,F.baseline.2,G.baseline.2⟩ (h.marked ht ne)).2

theorem raise_origin (hx : F.Ray d x) (h : F.Lift G x x') (ht : F.Ray w t) (q : F.Lift G t t')
    (f : ¬B.N.Has {B.ref d,d} w) : F.Shared G (t+x) (t'+x') := by
  have ne : w ≠ d := fun e => f (B.N.member (by simp [e]))
  have tri : B.N.Triangle ∅ (B.ref d) d w := ⟨B.distinct (B.other d),f⟩
  have mark : F.Shared G (F.reference d+t) (G.reference d+t') := by
    unfold reference
    split
    · next e =>
        subst d
        apply q.along_b ht
        rw [pair_comm B.a B.b]
        simpa only [Frame.ref,if_true] using f
    · next e =>
        apply q.marked ht
        exact fun g => f (B.N.member (by simp [Frame.ref,e,g]))
  exact (Shared.affine_sum (F.ref_ray d) (G.ref_ray d) ht (q.read ht).1 hx (h.read hx).1
    ne tri.rotate.apex mark (h.read hx).2).2

end Lift
end QIso.Projective.Patch
