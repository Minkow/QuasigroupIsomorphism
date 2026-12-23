import Quasigroup.FollowGuided

/-! A specified small-mark orbit has only the old target mark as a menu. An arbitrary rapid tuple has the entire located target orbit set as its menu. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Follow
open Finset Geometry Agenda Equiv
universe u v w t
variable {α : Type u}
variable [Fintype α] {P Q : Table α} {H : Stage P} {K : Stage Q}
  {C D : Config P} {s : Stack.Scale} {n z k : ℕ} {p : Page H} {L : List (Page H)}
namespace View
variable {g : Perm α}
variable (V : View (pos H (p::L)) Q)

def single (i : H.Orbits) (hi : i ∈ p.mark) :
    Fork V (enlarged H (p::L) {i}) p.mark.card :=
  Fork.indexed V _ V.top (fun y => V.takeOne i y)
    (fun y _ => V.guided_sub (V.oneGuide i y)) (by
      intro g t
      obtain ⟨j,rfl,e,_⟩ := V.locate t
      exact ⟨(V.count t).le,j.action i,e ▸ mem_image_of_mem j.action hi,
        V.guided_in (V.oneGuide i (j.action i)) j t (image_singleton _ _) trivial⟩)

variable (T : Finset (H.scope p.mark).Orbits)

abbrev Tuple := ↥T → V.localStage.Orbits

def tupleGuide (x : V.Tuple T) :
    Guide H V.stage (p.lift T) (V.up (univ.image x))
      (specify H V.stage (fun i : ↥T => (H.includeScope p.mark).name i.val)
        (fun i => (V.stage.includeScope V.top).name (x i))) ↥T where
  src i := (H.includeScope p.mark).name i.val
  dst i := (V.stage.includeScope V.top).name (x i)
  list := univ.toList
  fills := by
    apply congrArg H.spanned
    ext i
    constructor
    · intro h
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp h)
      exact mem_image.mpr ⟨j.val,j.property,rfl⟩
    intro h
    obtain ⟨j,m,rfl⟩ := mem_image.mp h
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨⟨j,m⟩,mem_toList.mpr (mem_univ _),rfl⟩)
  labels i _ _ _ h := mem_singleton.symm.trans ((h i).trans mem_singleton)

def takeTuple (x : V.Tuple T) : View (enlarged H (p::L) (p.lift T)) Q :=
  V.guided (V.tupleGuide T x)

theorem tuple_size (d : (H.scope p.mark).Arrow V.localStage) :
    Fintype.card (V.Tuple T) = p.tuples T.card := by
  unfold Tuple Page.tuples
  rw [Fintype.card_fun,Fintype.card_coe,Fintype.card_congr d.action]

theorem tuple_exact {j : H.Arrow V.stage} {d : (H.scope p.mark).Arrow V.localStage}
    (t : V.Tracks j d) (live : j.e ∈ V.live) :
    j.e ∈ (V.takeTuple T (fun i => d.action i.val)).live := by
  apply V.guided_in (V.tupleGuide T (fun i => d.action i.val)) j live
  · rw [t.up_eq]
    apply congrArg V.up
    ext i
    constructor
    · intro m
      obtain ⟨r,h,rfl⟩ := mem_image.mp m
      exact mem_image.mpr ⟨⟨r,h⟩,mem_univ _,rfl⟩
    intro m
    obtain ⟨r,_,rfl⟩ := mem_image.mp m
    exact mem_image.mpr ⟨r.val,r.property,rfl⟩
  exact (specify_iff j).mpr fun i => (t.2.1 i.val).symm

def rapid : Fork V (enlarged H (p::L) (p.lift T)) (p.tuples T.card) :=
  Fork.indexed V _ univ (V.takeTuple T) (fun x _ => V.guided_sub (V.tupleGuide T x))
    (by
      intro g h
      obtain ⟨j,d,rfl,t⟩ := V.nested h
      exact ⟨(card_univ.trans (V.tuple_size T d)).le,_,mem_univ _,V.tuple_exact T t h⟩)

end View

end QIso.Follow

