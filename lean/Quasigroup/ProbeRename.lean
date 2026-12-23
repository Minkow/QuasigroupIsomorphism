import Quasigroup.CircuitRename

/-! The settled predicate tests are invariant under rank
isomorphism, including the two tests inside a component. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Geometry.Rank.Rename
open Finset Prefix Probe
universe u v
variable {X : Type u} {Y : Type v} [DecidableEq X] [DecidableEq Y]
    {R : Rank X} {N : Rank Y} (u : R.Rename N)
    {S : Finset X} {x y z : X} {l k b C : ℕ}

theorem inner (i : R.Interior S x y z) :
    N.Interior (S.image u.e) (u.e x) (u.e y) (u.e z) := by
  have e := (u.has _ _).mp i.on
  have a := mt (u.has _ _).mpr i.first
  have d := mt (u.has _ _).mpr i.second
  simp only [image_insert] at e a d
  exact ⟨e,a,d⟩

theorem fan {t : Fin l → X} (g : R.Fan S x y t) :
    N.Fan (S.image u.e) (u.e x) (u.e y) (u.e ∘ t) :=
  ⟨fun j => u.inner (g.inner j),fun i j ne => (u.apart _ _ _).mp (g.apart i j ne)⟩

theorem long {w : List X} (h : R.Long x y l w) : N.Long (u.e x) (u.e y) l (w.map u.e) := by
  obtain ⟨a,b,t,g⟩ := h
  have e := (u.free _ _).mp a
  rw [image_empty] at e
  rw [Long,u.send_list]
  exact ⟨e,(u.apart _ _ _).mp b,_,u.fan g⟩

theorem endPoints {w : List X} (h : R.Ends S l w) : N.Ends (S.image u.e) l (w.map u.e) := by
  obtain ⟨x,y,t,rfl,a,g⟩ := h
  exact ⟨_,_,_,rfl,(u.apart _ _ _).mp a,u.fan g⟩

theorem through {T : Finset Y} (w : Marked S T) (eq : w.e = u.e)
    {f : List (↥S) → Prop} {g : List (↥T) → Prop} {L : List X}
    (keep : ∀ t, f t → g (t.map w.sub)) (h : liftTest (inclusion S) f L) :
    liftTest (inclusion T) g (L.map u.e) := by
  obtain ⟨t,h,rfl⟩ := h
  refine ⟨_,keep t h,?_⟩
  rw [List.map_map,List.map_map,← eq]
  rfl

theorem ends_test {T : Finset Y} (w : Marked S T) (eq : w.e = u.e) {L : List X}
    (h : ends R S x y l L) : ends N T (u.e x) (u.e y) l (L.map u.e) := by
  obtain ⟨a,b,rfl,rfl,v⟩ := h
  exact ⟨w.sub a,w.sub b,congrArg (· a.val) eq,congrArg (· b.val) eq,
    u.through w eq (fun _ => (u.restriction w eq).long) v⟩

theorem base_test {T : Finset Y} (w : Marked S T) (eq : w.e = u.e) {L V : List X}
    (h : base R S V l L) : base N T (V.map u.e) l (L.map u.e) := by
  obtain ⟨B,e,sz,free,t⟩ := h
  have c := card_image_of_injective B w.sub.injective
  let q := u.restriction w eq
  refine ⟨B.image w.sub,?_,by rw [c,sz,List.length_map],?_,?_⟩
  · change (B.image w.sub).image Subtype.val = _
    rw [w.sub_image,eq,u.send_list,show B.image Subtype.val = V.toFinset from e]
  · exact ((q.rank B).symm.trans free).trans c.symm
  exact u.through w eq (fun _ => q.endPoints) t

variable [Fintype X] [Fintype Y]

theorem check_push (a : Kind b C) (P L : List X) (h : check R k a P L) :
    check N k a (P.map u.e) (L.map u.e) := by
  rcases a with (_|_)|⟨_|_,j,t⟩
  · rcases P with _|⟨x,_|⟨y,P⟩⟩ <;> simp only [check] at h
    · obtain ⟨y,rfl,e⟩ := h
      exact ⟨u.e y,rfl,(u.nearby _ _ _).mp e⟩
  · rcases P with _|⟨x,_|⟨y,P⟩⟩ <;> simp only [check] at h
    · obtain ⟨y,rfl,e,p⟩ := h
      exact ⟨u.e y,rfl,(u.live _).mp e,(u.connected _ _ _).mp p⟩
  · rcases P with _|⟨x,_|⟨y,_|⟨z,P⟩⟩⟩ <;> simp only [check] at h
    · exact u.ends_test ⟨u.e,u.part _ _⟩ rfl h
  rcases P with _|⟨x,P⟩ <;> simp only [check] at h
  exact u.base_test ⟨u.e,u.part _ _⟩ rfl h

theorem check_iff (k : ℕ) (a : Kind b C) (P L : List X) :
    check R k a P L ↔ check N k a (P.map u.e) (L.map u.e) := by
  refine ⟨u.check_push a P L,?_⟩
  intro h
  simpa [symm,List.map_map] using u.symm.check_push _ _ _ h

end QIso.Geometry.Rank.Rename
