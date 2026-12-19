import ZilberPink.AAKFinite
import ZilberPink.AAKScale

/-!
# Selecting nearby regular points with simultaneous differential estimates

Each subvariety may be different and no complexity bound on its
equations, singularities or local parametrizations is used.
-/

namespace ZilberPink.Coordinates.ProjectiveModel

open Filter Set Sampling Precision MvPolynomial
open scoped Topology
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n m d : ℕ} {M : ProjectiveModel X n}
    {L : Ultrafilter ℕ} {u : ℕ → ℕ} {g h : ℝ} {b : ℕ → X} {x : X} {Z : ℕ → Subvariety X}
    {j : Fin n} {F : X → Vec m} {P : Matrix (Fin n) (Fin m) ℂ}

theorem exists_graph_points (hs : M.Smooth) (hu : 0 ≤ h ∧ Tendsto u (L : Filter ℕ) atTop)
    (hg : h < g) (ht : Tendsto (M.point ∘ b) (L : Filter ℕ) (𝓝 (M.point x)))
    (hj : M.rep x j ≠ 0) (hF : M.GermAnalytic F x)
    (hp : M.Near x (fun t => P.mulVec (F t) = M.chart j t))
    (hz : ∀ᶠ a in (L : Filter ℕ), b a ∈ (Z a : Set X)) (hd : ∀ᶠ a in (L : Filter ℕ), (Order.height (Z a)).toNat = d) :
    ∃ (y : ℕ → X) (s : Fin d → Fin n) (W : ℕ → Matrix (Fin m) (Fin d) ℂ),
      Tendsto (M.point ∘ y) (L : Filter ℕ) (𝓝 (M.point x)) ∧
      (∀ i, Negligible L u h (fun a => M.chart j (b a) i - M.chart j (y a) i)) ∧
      ∀ᶠ a in (L : Filter ℕ), y a ∈ (Z a : Set X) ∧ M.rep (y a) j ≠ 0 ∧
        (∃ B : M.ImmersedPlot (Z a) (y a) d, B.GraphBasis j F P s (W a)) ∧
        ∀ p ∈ tests (Fin m) (u a), ∀ i, ‖polyDiff p (F (y a)) ((W a).col i)‖^2 ≤
          4 * ‖eval (F (y a)) p‖ * (n / penalty m (u a) (sampleRadius (u a) g)) := by
  classical
  obtain ⟨B⟩ := hs.2.exists_local_plot x
  let U := {w : M.Points | M.rep (M.value w) j ≠ 0 ∧ M.GermAnalytic F (M.value w) ∧
    P.mulVec (F (M.value w)) = M.chart j (M.value w)}
  have hU : U ∈ 𝓝 (M.point x) := (M.eventually_point_iff _ _).mpr
    (((M.isOpen_points_iff _).mp (M.isOpen_points_chart j) _ hj).and (hF.near.and hp))
  obtain ⟨K,hK,hc,hsub⟩ := B.compact_nhds hU
  have hjK (w) (hw : w ∈ K) := (hsub hw).1
  have hFK (w) (hw : w ∈ K) := (hsub hw).2.1
  have hpK (w) (hw : w ∈ K) := (hsub hw).2.2
  have hcont : ContinuousOn (F ∘ M.value) K := fun w hw => (hFK w hw).continuousAt.continuousWithinAt
  obtain ⟨R,hR⟩ := hc.exists_bound_of_continuousOn hcont
  let r := fun a => sampleRadius (u a) g
  have hr (a) : 0 < r a := Real.exp_pos _
  have hsmall : Negligible L u h (fun a => (r a : ℂ)) := negligible_sampleRadius hg
  have hlim : Tendsto r (L : Filter ℕ) (𝓝 0) := Complex.continuous_re.continuousAt.tendsto.comp (hsmall.tendsto_zero hu)
  have hgap := M.chart_interior_eventually hK hjK ht hlim (.of_forall fun a => (hr a).le)
  let A := fun a (s : Fin d → Fin n) (y : X) (W : Matrix (Fin m) (Fin d) ℂ) =>
    y ∈ (Z a : Set X) ∧ M.point y ∈ K ∧ ‖M.chart j y - M.chart j (b a)‖ ≤ r a ∧
      (∃ B : M.ImmersedPlot (Z a) y d, B.GraphBasis j F P s W) ∧
      ∀ p ∈ tests (Fin m) (u a), ∀ i, ‖polyDiff p (F y) (W.col i)‖^2 ≤
        4 * ‖eval (F y) p‖ * (n / penalty m (u a) (r a))
  have he : ∀ᶠ a in (L : Filter ℕ), ∃ s y W, A a s y W := by
    filter_upwards [hz,hd,ht.eventually hK,hgap,hu.2.eventually (eventually_ge_atTop 3),
      hu.2.eventually (eventually_ge_atTop m),
      (tendsto_natCast_atTop_atTop.comp hu.2).eventually (eventually_ge_atTop R)]
      with a hz hd hb hh h₃ hm hR'
    exact M.exists_test_basis hc hb hz hjK hFK hpK (hr a) h₃ hm (fun v hv => (hR v hv).trans hR') hh hd
  obtain ⟨s,h₁⟩ := Ultrafilter.eventually_exists_iff.mp he
  choose y W hW using show ∀ a, ∃ y W, (∃ y W, A a s y W) → A a s y W by
    intro a
    by_cases ha : ∃ y W, A a s y W
    · obtain ⟨y,W,h⟩ := ha
      exact ⟨y,W,fun _ => h⟩
    exact ⟨x,0,fun h => (ha h).elim⟩
  have ha := h₁.mono fun a ha => hW a ha
  have hy (i) : Negligible L u h (fun a => M.chart j (b a) i - M.chart j (y a) i) := by
    apply hsmall.of_norm_le
    filter_upwards [ha] with a ha
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (hr a),norm_sub_rev]
    exact (norm_le_pi_norm (M.chart j (y a) - M.chart j (b a)) i).trans ha.2.2.1
  have hj' : ∀ᶠ a in (L : Filter ℕ), M.rep (y a) j ≠ 0 := ha.mono fun _ ha => hjK _ ha.2.1
  refine ⟨y,s,W,M.tendsto_point_of_chart hj hj' ?_,hy,ha.mono fun a ha => ⟨ha.1,hjK _ ha.2.1,ha.2.2.2⟩⟩
  have ht' : Tendsto (M.chart j ∘ b) (L : Filter ℕ) (𝓝 (M.chart j x)) := (M.continuousAt_chart hj).tendsto.comp ht
  apply tendsto_pi_nhds.mpr
  intro i
  simpa only [Function.comp_apply,sub_sub_cancel,sub_zero] using
    (tendsto_pi_nhds.mp ht' i).sub ((hy i).tendsto_zero hu)

end
end ZilberPink.Coordinates.ProjectiveModel
