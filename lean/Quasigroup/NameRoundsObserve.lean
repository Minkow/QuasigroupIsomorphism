import Quasigroup.NameRoundsClasses

/-! A match of final edge tables respects witnesses at every earlier round, even if no point isomorphism exists. The uniform-witness property is used only for a nonroot output. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.NameRounds
open Equiv Short Schreier Glue Geometry Outline NameLift
universe u v w t
variable {α β V W : Type u} [Fintype α] [Fintype β] {P : Table α} {Q : Table β}
  {A : Profile P V} {B : Profile Q W} {j n c : ℕ} {ε : ℝ}
set_option maxHeartbeats 2500000
set_option synthInstance.maxSize 16000
set_option synthInstance.maxHeartbeats 260000
variable [Add V] [Add W] {d : A.Names ≃ B.Names} {g : V ≃+ W}

def Follows (d : A.Names ≃ B.Names) (f : Index A j ≃ Index B j) :=
  ∀ x y, d (A.name x) = B.name y → f (label A j x) = label B j y

variable {f : Index A j ≃ Index B j}

omit [Add V] [Add W] in
theorem Follows.symm (h : Follows d f) : Follows d.symm f.symm :=
  fun y x o => f.symm_apply_eq.mpr (h x y (d.symm_apply_eq.mp o).symm).symm

def change {I J : Type u} (f : I ≃ J) : More I ≃ More J :=
  sumCongr f (prodCongr (Equiv.refl Slot) (prodCongr f f))

theorem send (m : Match A B d g) (h : Follows d f) {x : α} {y : β}
    (r : d (A.name x) = B.name y) (s : Slot) (i k : Index A j)
    (q : (s,i,k) ∈ observe P ↑A.H.S (relation A j) x) :
    (s,f i,f k) ∈ observe Q ↑B.H.S (relation B j) y := by
  obtain ⟨o,a,b,p,t,rfl⟩ := q
  have u := mt (m.membership r).mpr o
  have e := (m.edge s (A.name a) (A.name b) (A.name (Slot.eval P s a b))).mp
    ⟨a,b,rfl,rfl,rfl⟩
  rw [r] at e
  obtain ⟨v,w,vn,wn,eq⟩ := B.locate s _ _ y u e
  exact ⟨u,v,w,(h a v vn.symm).symm.trans (congrArg f p),
    (h b w wn.symm).symm.trans (congrArg f t),eq⟩

theorem exchange (m : Match A B d g) (h : Follows d f) {x : α} {y : β}
    (r : d (A.name x) = B.name y) (s : Slot) (i k : Index A j) :
    (s,i,k) ∈ observe P ↑A.H.S (relation A j) x ↔
    (s,f i,f k) ∈ observe Q ↑B.H.S (relation B j) y := by
  refine ⟨send m h r s i k,fun q => ?_⟩
  simpa only [symm_apply_apply] using
    (send m.symm h.symm (d.symm_apply_eq.mpr r.symm) s (f i) (f k) q)

end QIso.NameRounds

