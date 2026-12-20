import ZilberPink.TubeExceptionalMatch

/-! Every complex configuration with an arbitrary ordinary mark occurs on a stable model. -/

namespace ZilberPink.MeridianOrbit

open Set Filter Function Arithmetic Trace Energy Energy.Characters
open scoped Topology
noncomputable section

variable {r : ℕ} {X Y Z : Plane}

open Coordinates TubeModel Fuchsian.Infinitesimal.Equations

private theorem plane_ext (hp : X.P = Y.P) (hw : X.w.val = Y.w.val) : X = Y := by
  obtain ⟨P,x⟩ := X
  obtain ⟨Q,y⟩ := Y
  change P = Q at hp
  subst Q
  exact congrArg (Plane.mk P) (Subtype.ext hw)

private def markedFamily {T : ModelObj} {ht : T.M.StableOverAlgebraics} {q : ℕ}
    (v : Fin q → RelativeLine.Site ht) (w : RelativeLine.Site ht)
    (hi : ∀ t, Injective (fun i => (v i).value t))
    (hw : ∀ t i, (v i).value t ≠ w.value t) : Family T.M.Points q where
  X t := ⟨Finset.univ.image (fun i => (v i).value t),⟨w.value t,by
    rintro h
    obtain ⟨i,_,he⟩ := Finset.mem_image.mp h
    exact hw t i he⟩⟩
  basepoint := w.value.continuous
  sites t := ⟨fun i => (v i).value t,hi t⟩
  cover t := by simp
  branch _ t i := (v i).value t
  center _ := rfl
  local_branch _ := Eventually.of_forall fun _ =>
    ⟨(continuous_pi fun i => (v i).value.continuous).continuousAt,by simp⟩

/-- Treat the distinguished point as an extra coordinate before deleting the other sites. -/
theorem exists_family (X : Plane) :
    ∃ (T : ModelObj) (ht : T.M.StableOverAlgebraics) (v : Fin X.P.card → RelativeLine.Site ht)
      (D : Family T.M.Points X.P.card) (t : T.M.Points), Presents v D ∧ D.X t = X := by
  let P := insert X.w.val X.P
  obtain ⟨_,_,⟨A⟩⟩ := envelope_nonempty P
  have h (u : ℂ) (hu : u ∈ P) : ∃ i, (A.v i).value A.b = u := by
    change u ∈ range (fun i => (A.v i).value A.b)
    rw [A.presents,A.center]
    exact hu
  obtain ⟨j,hj⟩ := h X.w.val (Finset.mem_insert_self _ _)
  choose s hs using fun i => h (numbered X.P i) (Finset.mem_insert_of_mem (numbering X.P i).property)
  have hi : Injective s := fun i l he => numbered_injective ((hs i).symm.trans (he ▸ hs l))
  have hn (i) : s i ≠ j := by
    intro he
    have hh := hs i
    rw [he,hj] at hh
    exact X.w.property (hh.symm ▸ show numbered X.P i ∈ X.P from (numbering X.P i).property)
  let v := fun i => A.v (s i)
  let D := markedFamily v (A.v j) (fun t => (A.injective t).comp hi) (fun t i he => hn i (A.injective t he))
  refine ⟨A.T,A.ht,v,D,A.b,D.cover,plane_ext ?_ hj⟩
  change Finset.univ.image (fun i => (A.v (s i)).value A.b) = X.P
  rw [funext hs,numbered_image]

end
end ZilberPink.MeridianOrbit
