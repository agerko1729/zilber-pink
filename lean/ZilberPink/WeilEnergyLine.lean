import ZilberPink.WeilEnergyMetric
import ZilberPink.ZKLine

/-!
# The canonical path-cover metric on a punctured line

The deck action in this metric uses the loop matrices of the
given integral variation.
-/

namespace ZilberPink.Coordinates.AffineLine

open Energy Hermitian PathCover Filter Set
open scoped Topology

variable {P : Finset ℂ} {r : ℕ} (V : Variation (model P) r) (w : punctured P)

noncomputable def weilMarking :
    Variation.WeilMarking (puncturedCover P w) (model P) ((model P).value (classicalLine P w)) := by
  let F : C(punctured P, (model P).Points) := ⟨classicalLine P,(classicalLine P).continuous⟩
  refine ⟨imagePath F,continuous_imagePath F,FundamentalGroup.map F w,imagePath_deck F,?_⟩
  intro L z _ ha
  refine ⟨0,Eventually.of_forall (fun _ => by simp),analyticAt_pi_iff.mpr fun i => ?_⟩
  fin_cases i
  · simpa [Function.comp_def] using (analyticAt_const : AnalyticAt ℂ (fun _ : ℂ => (1 : ℂ)) z)
  simp only [Function.comp_apply,chart_zero]
  exact ha

noncomputable def weilMetric : FlatMetric (puncturedCover P w) (V.loopMatrices (classicalLine P) w) :=
  V.weilMetric (weilMarking w)

theorem weilMetric_value (q : Total w) :
    (weilMetric V w).value q =
      let y := (model P).value (classicalLine P q.proj)
      pull (V.arcChange (classicalLine P) q.path).l (weilForm V.weight V.label (V.Q y) (V.H y y)) := by
  change V.weilValue ((weilMarking w).lift q) = _
  rw [V.weilValue_eq]
  obtain ⟨y,γ⟩ := q
  obtain ⟨p,rfl⟩ := Path.Homotopic.Quotient.mk_surjective γ
  rfl

end ZilberPink.Coordinates.AffineLine
