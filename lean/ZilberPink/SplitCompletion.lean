import ZilberPink.SplitFiniteAction

/-!
# Profinite completions of split exact sequences

With finitely generated kernel the completed kernel injects
and has exactly the required image. The proof uses compactness
and finite permutation actions on translates of homomorphisms.
-/

namespace ZilberPink.Trace.SplitExact

open Set Function ProfiniteGrp
noncomputable section

variable {N E B : Type} [Group N] [Group E] [Group B]
    {i : N →* E} {p : E →* B} {s : B →* E} (D : SplitExact i p s)

include D

theorem completed_split : RightInverse (completedMap s) (completedMap p) :=
  completed_ext ((completedMap_continuous p).comp (completedMap_continuous s)) continuous_id
    (fun t => by simp [D.split t])

theorem completed_range : (completedMap i).range = (completedMap p).ker := by
  have h : ∀ x, completedMap p (completedMap i x) = 1 :=
    completed_ext ((completedMap_continuous p).comp (completedMap_continuous i)) continuous_const
      (fun t => by simp [D.trivial])
  refine le_antisymm (by rintro _ ⟨x,rfl⟩; exact h x) ?_
  let r := fun t : Completion E => (completedMap s (completedMap p t))⁻¹ * t
  have hc : Continuous r := ((completedMap_continuous s).comp (completedMap_continuous p)).inv.mul continuous_id
  have hg : range (eta E) ⊆ r ⁻¹' range (completedMap i) := by
    rintro _ ⟨x,rfl⟩
    refine ⟨eta N (D.shift x 1),?_⟩
    simp [r,D.shift_spec]
  intro t ht
  have hr := closure_minimal hg ((isCompact_range (completedMap_continuous i)).isClosed.preimage hc) (dense_eta E t)
  change r t ∈ range (completedMap i) at hr
  rw [show r t = t by simp [r,show completedMap p t = 1 from ht]] at hr
  exact hr

private theorem finite_eq (hf : Group.FG N) {P : ProfiniteGrp.{0}} [Finite P]
    (f : Completion N →* P) (hc : Continuous f)
    {x y : Completion N} (h : completedMap i x = completedMap i y) : f x = f y := by
  obtain ⟨G,hG,hfG,g,v,hv⟩ := D.finite_detection hf (f.comp (eta N))
  letI := hG
  letI := hfG
  letI : TopologicalSpace G := ⊥
  haveI : DiscreteTopology G := ⟨rfl⟩
  let Q := ProfiniteGrp.of G
  let c := ProfiniteCompletion.lift (P := Q) (GrpCat.ofHom g)
  have he (t : E) : c.hom (eta E t) = g t :=
    congrArg (fun a => a.hom t) (ProfiniteCompletion.lift_eta (P := Q) (GrpCat.ofHom g))
  have hh : ∀ z, v (c.hom (completedMap i z)) = f z := by
    apply completed_ext ((continuous_of_discreteTopology (f := v)).comp
      (c.hom.continuous_toFun.comp (completedMap_continuous i))) hc
    intro n
    change v (c.hom (completedMap i (eta N n))) = f (eta N n)
    rw [completedMap_eta,he]
    exact hv n
  rw [← hh,← hh,h]

theorem completed_injective (hf : Group.FG N) : Injective (completedMap i) := by
  intro x y he
  apply Subtype.ext
  funext H
  let d := ProfiniteCompletion.diagram (GrpCat.of N)
  let π := (limitCone d).π.app H
  haveI : Finite (d.obj H) := inferInstanceAs (Finite (N ⧸ H.toSubgroup))
  exact D.finite_eq hf π.hom.toMonoidHom π.hom.continuous_toFun he

theorem completed (hf : Group.FG N) : SplitExact (completedMap i) (completedMap p) (completedMap s) :=
  ⟨D.completed_injective hf,D.completed_range,D.completed_split⟩

end
end ZilberPink.Trace.SplitExact
