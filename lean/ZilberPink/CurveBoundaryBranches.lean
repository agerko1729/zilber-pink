import ZilberPink.ACKAssembly
import ZilberPink.CurveBoundaryLimit

/-!
# Meromorphic branches of a curve over a punctured line
-/

namespace ZilberPink.Coordinates.ProjectiveModel.CurveProjection

open Set Filter Energy.Hermitian
open scoped Topology
noncomputable section

variable {T : Type} [TopologicalSpace T] {n : ℕ} {N : ProjectiveModel T n}
    {P : Finset ℂ} (G : N.CurveProjection P)

private def liftPolynomial : Polynomial ℂ →+* PrimeChart.Pol 1 :=
  Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X 0)

private theorem eval_liftPolynomial (z : ℂ) :
    (MvPolynomial.eval (fun _ : Fin 1 => z)).comp liftPolynomial = Polynomial.evalRingHom z := by
  ext <;> simp [liftPolynomial]

theorem meromorphicCurveAt_of_lift {s : ℂ → T} {p : ℂ}
    (ha : ∀ᶠ t in 𝓝[≠] p, N.HolomorphicCurveAt s t)
    (hm : MeromorphicAt (AffineLine.coord ∘ G.f ∘ s) p) : N.MeromorphicCurveAt s p := by
  let g := fun t (_ : Fin 1) => AffineLine.coord (G.f (s t))
  have hv : MeromorphicAt g p := by
    obtain ⟨l,hl⟩ := hm
    exact ⟨l,analyticAt_pi_iff.mpr fun _ => hl⟩
  refine ⟨G.j,.of_forall fun _ => G.coord_ne _,fun i => ?_⟩
  obtain ⟨q,hq,he⟩ := G.monic i
  apply Fuchsian.meromorphicAt_of_monic (hq.map liftPolynomial) hv
  · exact ha.mono fun t h => (analyticAt_pi_iff.mp (h.analytic_chart (G.coord_ne _)) i).differentiableAt
  refine .of_forall fun t => ?_
  rw [Polynomial.eval₂_map,show g t = fun _ => AffineLine.coord (G.f (s t)) from rfl,eval_liftPolynomial]
  exact he (s t)

theorem exists_meromorphic_branches {g : ℂ → ℂ} {p : ℂ}
    (hm : MeromorphicAt g p) (hg : ∀ᶠ t in 𝓝[≠] p, AnalyticAt ℂ g t ∧ g t ∉ P) :
    ∃ (I : Type) (_ : Finite I) (F : I → ℂ → T),
      (∀ i, N.MeromorphicCurveAt (F i) 0) ∧
      (∀ i t, t ∈ finiteEnd 0 1 → N.HolomorphicCurveAt (F i) t) ∧
      ∀ U ∈ 𝓝[≠] (0 : ℂ), ∀ᶠ t in 𝓝[≠] p, ∀ y : T, AffineLine.coord (G.f y) = g t →
        ∃ i, ∃ u ∈ U, F i u = y := by
  obtain ⟨I,hI,F,A,ha,h₀,he,h,h'⟩ := G.exists_branches_over hg
  refine ⟨I,hI,F,fun i => G.meromorphicCurveAt_of_lift (eventually_mem_unitDisk.mono (h i)) ?_,h,h'⟩
  exact ((h₀.symm ▸ hm).comp_analyticAt ha).congr (eventually_mem_unitDisk.mono fun t ht => (he i t ht).symm)

end
end ZilberPink.Coordinates.ProjectiveModel.CurveProjection
