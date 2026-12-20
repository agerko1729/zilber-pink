import ZilberPink.SpinPermuteCoordinates
import ZilberPink.SpinPermuteCover

/-! Finitely many subvarieties of a countable family suffice near a scalar incidence. -/

namespace ZilberPink.Coordinates.ScalarIncidence

open Set Function Filter
open scoped Topology
noncomputable section

open AffinePrincipal
variable {d : ℕ} {p : PrimeChart.Pol d} (hp : p ≠ 0)

private theorem affine_equations (Y : Subvariety (obj p hp).X) :
    ∃ q : PrimeChart.Pol (d+1) → Vec d → ℂ, (∀ i y, AnalyticAt ℂ (q i) y) ∧
      ∀ x, x ∈ (Y : Set (obj p hp).X) ↔ ∀ i, q i (vec p x) = 0 := by
  classical
  obtain ⟨C,hC,he⟩ := ((model p).closed_iff _).mp Y.isClosed
  obtain ⟨E,hE⟩ := hC.1
  let q := fun i v => MvPolynomial.eval (Fin.cons 1 v) (if i ∈ E then i else 0)
  refine ⟨q,fun i y => ?_,fun x => ?_⟩
  · have h := AnalyticAt.aeval_mvPolynomial (analyticAt_pi_iff.mp (analytic_cons y)) (if i ∈ E then i else 0)
    simpa only [MvPolynomial.aeval_eq_eval] using h
  rw [he]
  change (model p).rep x ∈ C ↔ _
  rw [(model p).cone_chart (nonzero p x) hC,hE]
  simp only [q,cons_vec]
  constructor
  · intro h i
    by_cases hi : i ∈ E
    · rw [if_pos hi]; exact h i hi
    simp only [if_neg hi,map_zero]
  intro h i hi
  simpa only [if_pos hi] using h i

theorem finite_subvariety_cover {S : Set (Subvariety (obj p hp).X)} (hc : S.Countable)
    {f : (obj p hp).X → ℂ} {x : (obj p hp).X} (hf : (obj p hp).M.GermAnalytic f x)
    (h : (obj p hp).M.Near x (fun y => f y = 0 → y ∈ locus S)) :
    ∃ F : Finset (Subvariety (obj p hp).X), (F : Set _) ⊆ S ∧
      (obj p hp).M.Near x (fun y => f y = 0 → ∃ Y ∈ F, y ∈ (Y : Set (obj p hp).X)) := by
  classical
  letI := hc.to_subtype
  choose q hq he using fun i : S => affine_equations hp i.val
  obtain ⟨g,hg,he'⟩ := germ_formula (p:=p) hf
  have hu : ∀ᶠ y in 𝓝 (vec p x), g y = 0 → ∃ i : S, ∀ j, q i j y = 0 := by
    filter_upwards [to_vec (he'.and h)] with y hy hz
    obtain ⟨z,rfl,hz',hs⟩ := hy
    obtain ⟨T,hT,ht⟩ := mem_iUnion₂.mp (hs (hz'.trans hz))
    exact ⟨⟨T,hT⟩,(he ⟨T,hT⟩ _).mp ht⟩
  obtain ⟨F,hF⟩ := finite_cover hg q hq hu
  refine ⟨F.image Subtype.val,?_,(he'.and (of_vec (p:=p) hF)).mono ?_⟩
  · intro T hT
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hT
    exact i.property
  intro y hy hh
  obtain ⟨i,hi,hj⟩ := hy.2 (hy.1.symm.trans hh)
  exact ⟨i.val,Finset.mem_image_of_mem _ hi,(he i y).mpr hj⟩

end
end ZilberPink.Coordinates.ScalarIncidence
