import Quasigroup.WiringOrder

/-! Order the variables once. Both the cell map and the group homomorphism are bijective, including on the empty index set. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Wiring
open Plot Palette Finset Carry Glue
universe u v w z t
variable {I : Type v} (A : I → Axis.{u}) {Z : Type w} {J : Type z}
  {d T W a n : ℕ} {η ζ : ℝ}

theorem pack_onto {l : List I} (nd : l.Nodup) : Function.Surjective (pack A l) := by
  induction l with
  | nil => exact fun x => ⟨0,(Plot.constant x).symm⟩
  | cons i l ih =>
    obtain ⟨o,v⟩ := List.nodup_cons.mp nd
    intro z
    let x := along (ordered A l) (block (A i)) z
    obtain ⟨y,h⟩ := ih v x.1
    let u : Tuple A := Function.update y i x.2
    have e : pack A l u = pack A l y := (reading A l u y).mpr
      fun j m => Function.update_of_ne (fun b : j = i => o (b ▸ m)) _ _
    have f : u i = x.2 := Function.update_self _ _ _
    refine ⟨u,?_⟩
    rw [pack,e,h,f]
    rfl

theorem perm_onto {l : List I} (nd : l.Nodup) : Function.Surjective (perm A l) := by
  induction l with
  | nil => intro g; cases g; exact ⟨1,rfl⟩
  | cons i l ih =>
    obtain ⟨o,v⟩ := List.nodup_cons.mp nd
    intro g
    cases g with
    | cons b g =>
      obtain ⟨y,h⟩ := ih v g
      let u : Changes A := Function.update y i b
      have e : perm A l u = perm A l y := same A l u y
        fun j m => Function.update_of_ne (fun a : j = i => o (a ▸ m)) _ _
      have f : u i = b := Function.update_self _ _ _
      exact ⟨u,by rw [perm,e,h,f]⟩

variable [Fintype I]

abbrev layout := ordered A (enumeration I)

theorem width : (layout A).length = Fintype.card I := by rw [length,entries]

def cells : Tuple A ≃ Cell (layout A) :=
  Equiv.ofBijective (pack A (enumeration I))
    ⟨fun x y h => funext fun i => (reading A _ x y).mp h _ (all _ i),
      pack_onto A univ.nodup_toList⟩

abbrev map := representation A (enumeration I)

theorem relates (e : Changes A) (x : Tuple A) :
    (map A e).act (cells A x) = cells A (act A e x) := packed A _ e x

theorem bijective : Function.Bijective (map A) := by
  refine ⟨?_,perm_onto A univ.nodup_toList⟩
  intro g h w
  funext i
  apply AddEquiv.ext
  intro x
  let y : Tuple A := Pi.single i x
  have e := (cells A).injective ((relates A g y).symm.trans
    ((congrArg (fun e : Move (layout A) (layout A) => e.act (cells A y)) w).trans (relates A h y)))
  have b := congrFun e i
  simpa only [act,y,Pi.single_eq_same] using b

end QIso.Wiring

