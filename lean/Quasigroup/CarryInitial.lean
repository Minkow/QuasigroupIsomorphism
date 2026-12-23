import Quasigroup.CarryBudget
import Quasigroup.FollowAdmin

/-! The seed uses no matrices and has trivial source group. Retagging can restrict the old action without adding any new factor. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Carry
open Finset Equiv Geometry Follow Factors
universe u v w t
variable {α G Γ Λ : Type u} [Group G] [Group Γ] [Group Λ]
  [Fintype α] {P Q : Table α} {H H' : Stage P} {K K' : Stage Q}
  {m n z k : ℕ} {b : ℝ} {A B : Subgroup (Perm α)}
variable {o : Sheet H K} {v : Sheet H' K'} {f g : Perm α}
variable {l : List Axis.{u}} {β : ℝ}

theorem initial (P Q : Table α) (x y : α) (b : ℝ) :
    Certified (Sweep.boot P Q x y) [] b := by
  intro a
  have all := a.of_seed (Agenda.initial_set P x) (y := y) (fun f h => by
    have i : x ∈ (Agenda.first P x).S :=
      show x ∈ ((Agenda.first P x).S : Set α) from
        (Agenda.initial_set P x).symm.subset (P.seed _ (Set.mem_singleton _))
    have t := ((Sweep.boot P Q x y).check f h).labels x i
    exact (show x = x ↔ f x = y from t).mp rfl)
  haveI : Subsingleton a.group := ⟨fun p q => (all p).trans (all q).symm⟩
  let D : Cover a.group (space ([] : List Axis.{u})).T :=
    ⟨⊤,fun _ => ⟨1,Subgroup.mem_top _⟩⟩
  exact ⟨D,Cap.soluble,AxisLift.Encoded.trivial D⟩

theorem Certified.retain (c : Certified o l b) (i : Ink α) (p : Prop)
    (t : ∀ x ∈ H.S, ∀ y ∈ K.S, i.fit x y ↔ p) :
    Certified (o.retain i p t) l b := by
  apply c.same
  change (if p then o.data else Sheet.reject H.S).read.accepts ⊆ _
  split
  · exact Set.Subset.rfl
  intro x h
  simp [Pack.read,Sheet.reject,Reads,Raw] at h

omit [Fintype α] in
theorem nonempty_hit (o : Sheet H K) (f : Perm α) (h : f ∈ o.data.read.accepts) :
    Nonempty (Hit o) := by
  obtain ⟨_,⟨y,i,_⟩,_⟩ := h
  exact ⟨y.1,y.2,Option.mem_def.mp (Option.mem_toList.mp i)⟩

end QIso.Carry

