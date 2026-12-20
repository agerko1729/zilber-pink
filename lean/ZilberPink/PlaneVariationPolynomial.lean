import ZilberPink.PlaneVariationMaps
import ZilberPink.ACRMoving

/-! Flat comparison maps are polynomial in global frames of the logarithmic extensions. -/

namespace ZilberPink.Coordinates.PlaneVariation

open Filter Matrix
open scoped Topology Matrix.Norms.Elementwise
noncomputable section

variable {P : Finset ℂ}

private theorem polynomial_extension {f : ℂ → ℂ} (h : ∀ z ∉ P, AnalyticAt ℂ f z)
    (he : ∀ z ∈ P, ∃ g : ℂ → ℂ, AnalyticAt ℂ g z ∧ g =ᶠ[𝓝[≠] z] f)
    (hi : MeromorphicAt (fun t => f t⁻¹) 0) :
    ∃ q : Polynomial ℂ, ∀ z ∉ P, q.eval z = f z := by
  classical
  let g := fun z => if hz : z ∈ P then (he z hz).choose z else f z
  have hf (z : ℂ) (hz : z ∉ P) : g z = f z := dif_neg hz
  have ha (z : ℂ) : AnalyticAt ℂ g z := by
    by_cases hz : z ∈ P
    · refine (he z hz).choose_spec.1.congr ?_
      have hh := (he z hz).choose_spec.2.and (Fuchsian.eventually_off P z)
      filter_upwards [eventually_nhdsWithin_iff.mp hh] with t ht
      by_cases hn : t = z
      · subst t
        simp only [g,dif_pos hz]
      exact (ht hn).1.trans (hf _ (ht hn).2).symm
    exact (h z hz).congr ((P.finite_toSet.isClosed.isOpen_compl.eventually_mem hz).mono fun t ht => (hf t ht).symm)
  have hm : MeromorphicAt (fun t => g t⁻¹) 0 := by
    refine hi.congr ?_
    filter_upwards [Pole.near_back (none : Pole P)] with t ht
    exact (hf _ ht.2).symm
  obtain ⟨N,hN⟩ := Fuchsian.rational_of_power_bounds (P := ∅) (fun z _ => ha z) (by simp)
    (Fuchsian.powerBoundInfinity_of_inv (Fuchsian.powerBoundAt_of_meromorphic hm))
  obtain ⟨q,hq⟩ := hN (ContinuousLinearMap.id ℂ ℂ)
  refine ⟨q,fun z hz => ?_⟩
  simpa [Fuchsian.poles,hf z hz] using (hq z (by simp)).symm

variable {X : Type} [TopologicalSpace X] {n d e : ℕ} {M : ProjectiveModel X n}
    {f : ℂ → X} {V : Variation M d} {W : Variation M e} {hf : Curve M P f}
    {A : ℂ → Matrix (Fin e) (Fin d) ℂ} (F : Global V hf) (G : Global W hf)

theorem Global.polynomial_map (hA : FlatMap V W P f A) :
    ∃ Q : Matrix (Fin e) (Fin d) (Polynomial ℂ), ∀ z ∉ P,
      Q.map (Polynomial.evalRingHom z) = F.map G A z := by
  have hex (i : Fin e) (j : Fin d) : ∃ q : Polynomial ℂ, ∀ z ∉ P, q.eval z = F.map G A z i j := by
    refine polynomial_extension (fun z hz => analyticAt_pi_iff.mp
      (analyticAt_pi_iff.mp (F.analytic_map G hA hz) i) j) ?_ (F.mero_map_infinity G hA i j)
    intro z hz
    obtain ⟨b,hb,he⟩ := F.analytic_map_puncture G hA hz
    exact ⟨fun t => b t i j,analyticAt_pi_iff.mp (analyticAt_pi_iff.mp hb i) j,
      he.mono fun _ ht => congrArg (fun B : Matrix (Fin e) (Fin d) ℂ => B i j) ht⟩
  choose Q hQ using hex
  exact ⟨Q,fun z hz => Matrix.ext fun i j => hQ i j z hz⟩

theorem flatMap_of_rationalFiltered (hf : Curve M P f) (J : X → Vec d ≃ₗ[ℂ] Vec e)
    (hJ : V.RationalFiltered W J) :
    FlatMap V W P f (fun t => LinearMap.toMatrix' (J (f t)).toLinearMap) := by
  intro z hz
  filter_upwards [hf.near hz (hJ.local_markings (f z))] with t ht
  obtain ⟨hv,hw,he⟩ := ht
  let B := V.transition hv (V.covers _)
  let C := W.transition hw (W.covers _)
  let a := fun t => LinearMap.toMatrix' (J (f t)).toLinearMap
  have ht : a t * B.v = C.v * a z := by
    apply Matrix.ext_iff_mulVec.mpr
    intro v
    simp only [← mulVec_mulVec,a,LinearMap.toMatrix'_mulVec]
    exact he v
  change C.l * a t = a z * B.l
  calc
    _ = C.l * (a t * B.v) * B.l := by simp only [Matrix.mul_assoc,B.vl,Matrix.mul_one]
    _ = _ := by rw [ht,← Matrix.mul_assoc,C.lv,Matrix.one_mul]

end
end ZilberPink.Coordinates.PlaneVariation
