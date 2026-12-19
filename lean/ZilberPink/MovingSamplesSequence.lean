import ZilberPink.MovingSamplesFinite
import ZilberPink.SampleCorrection

/-!
# Simultaneous sampling without a bound on graph derivatives

The finite list eventually includes all coordinate projections.
Their differential inequalities give the velocity bounds.
-/

namespace ZilberPink.Coordinates.ProjectiveModel

open Filter Set MvPolynomial Precision Separation Sampling
open scoped Topology
noncomputable section

variable {X : Type} [TopologicalSpace X] {n : ℕ} {M : ProjectiveModel X n}
    {L : Ultrafilter ℕ} {u : ℕ → ℕ} {Z : ℕ → Subvariety X} {j : Fin n}


variable {g h : ℝ} {m d e : ℕ} {b : ℕ → X}
    {F : ℕ → X → Vec m} {P : Matrix (Fin n) (Fin m) ℂ}

private theorem moderate_of_square {v : ℕ → ℂ} (hv : Moderate L u g (fun a => v a ^ 2)) :
    Moderate L u g v := by
  intro t ht
  filter_upwards [hv t ht] with a ha
  rw [norm_pow] at ha
  by_cases h : ‖v a‖ ≤ 1
  · exact h.trans (Real.one_le_exp (by positivity))
  exact (show ‖v a‖ ≤ ‖v a‖^2 by nlinarith only [lt_of_not_ge h]).trans ha

variable [IrreducibleSpace X]

theorem exists_moving_samples (hu : 0 ≤ h ∧ Tendsto u (L : Filter ℕ) atTop)
    (hg : h < g) (hc : ((5*(2+m):ℕ):ℝ) ≤ g) (he : ((e+1:ℕ):ℝ) ≤ g)
    {K : ℕ → Set M.Points}
    (hK : ∀ᶠ a in (L : Filter ℕ), IsCompact (K a) ∧ M.point (b a) ∈ K a ∧
      ∀ w ∈ K a, M.rep (M.value w) j ≠ 0 ∧ M.GermAnalytic (F a) (M.value w) ∧
        (M.value w ∈ (Z a : Set X) → P.mulVec (F a (M.value w)) = M.chart j (M.value w)) ∧
        ‖F a (M.value w)‖ ≤ graphBound (u a) e ∧
        (sqLength (M.chart j (M.value w) - M.chart j (b a)) < (sampleRadius (u a) g)^2 → w ∈ interior (K a)))
    (hz : ∀ᶠ a in (L : Filter ℕ), b a ∈ (Z a : Set X)) (hd : ∀ᶠ a in (L : Filter ℕ), (Order.height (Z a)).toNat = d) :
    ∃ (y : ℕ → X) (s : Fin d → Fin n) (W : ℕ → Matrix (Fin m) (Fin d) ℂ),
      (∀ i, Negligible L u h (fun a => M.chart j (b a) i - M.chart j (y a) i)) ∧
      Samples L u g (fun a => F a (y a)) W ∧
      ∀ᶠ a in (L : Filter ℕ), y a ∈ (Z a : Set X) ∧ M.point (y a) ∈ K a ∧
        ‖M.chart j (y a) - M.chart j (b a)‖ ≤ sampleRadius (u a) g ∧
        ∃ B : M.ImmersedPlot (Z a) (y a) d, B.GraphBasis j (F a) P s (W a) := by
  classical
  have hu' : 0 ≤ g ∧ Tendsto u (L : Filter ℕ) atTop := ⟨hu.1.trans hg.le,hu.2⟩
  let r := fun a => sampleRadius (u a) g
  have hr (a) : 0 < r a := Real.exp_pos _
  have hsmall : Negligible L u h (fun a => (r a:ℂ)) := negligible_sampleRadius hg
  let p := fun a => graphPenalty m (u a) e (r a)
  have hp (a) : 0 < p a := graphPenalty_pos _ _ _ (hr a)
  let A := fun a (s : Fin d → Fin n) (y : X) (W : Matrix (Fin m) (Fin d) ℂ) =>
    y ∈ (Z a : Set X) ∧ M.point y ∈ K a ∧ ‖M.chart j y - M.chart j (b a)‖ ≤ r a ∧
      (∃ B : M.ImmersedPlot (Z a) y d, B.GraphBasis j (F a) P s W) ∧
      ∀ p ∈ tests (Fin m) (u a), ∀ i, ‖polyDiff p (F a y) (W.col i)‖^2 ≤
        4 * ‖eval (F a y) p‖ * (n / graphPenalty m (u a) e (r a))
  have hsel : ∀ᶠ a in (L : Filter ℕ), ∃ s y W, A a s y W := by
    filter_upwards [hz,hd,hK,hu.2.eventually (eventually_ge_atTop 3),hu.2.eventually (eventually_ge_atTop m)]
      with a hz hd hK h₃ hm
    obtain ⟨hc,hb,hK⟩ := hK
    exact M.exists_exp_basis hc hb hz (fun z h => (hK z h).1) (fun z h => (hK z h).2.1)
      (fun z h => (hK z h).2.2.1) (hr a) h₃ hm (fun z h => (hK z h).2.2.2.1) (fun z h => (hK z h).2.2.2.2) hd
  obtain ⟨s,h₁⟩ := Ultrafilter.eventually_exists_iff.mp hsel
  choose y W hW using show ∀ a, ∃ y W, (∃ y W, A a s y W) → A a s y W by
    intro a
    by_cases ha : ∃ y W, A a s y W
    · obtain ⟨y,W,h⟩ := ha
      exact ⟨y,W,fun _ => h⟩
    exact ⟨b a,0,fun h => (ha h).elim⟩
  have ha := h₁.mono fun a ha => hW a ha
  have hy (i) : Negligible L u h (fun a => M.chart j (b a) i - M.chart j (y a) i) := by
    apply hsmall.of_norm_le
    filter_upwards [ha] with a ha
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (hr a),norm_sub_rev]
    exact (norm_le_pi_norm (M.chart j (y a) - M.chart j (b a)) i).trans ha.2.2.1
  have hm (i) : Moderate L u g (fun a => F a (y a) i) := by
    apply (moderate_graphBound hu.2 ((Nat.cast_le.mpr (Nat.le_succ e)).trans he)).of_norm_le
    filter_upwards [ha,hK] with a ha hK
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (show 0 < graphBound (u a) e from Real.exp_pos _)]
    exact (norm_le_pi_norm _ _).trans (hK.2.2 _ ha.2.1).2.2.2.1
  let c := fun a => (4:ℂ) * ((n:ℂ) * (p a:ℂ)⁻¹)
  have hC : Moderate L u g c :=
    (moderate_const hu' 4).mul hu' ((moderate_const hu' n).mul hu' (moderate_inv_graphPenalty hu' hc he))
  have hb (q : ℕ → JetRing m) (hq : LowHeight L u q) (i : Fin d) :
      ∀ᶠ a in (L : Filter ℕ), ‖polyDiff (q a) (F a (y a)) ((W a).col i)^2‖ ≤ ‖c a * eval (F a (y a)) (q a)‖ := by
    filter_upwards [ha,hq.eventually_tests] with a ha hq
    have hh := ha.2.2.2.2 _ hq i
    dsimp only [c]
    rw [norm_pow,norm_mul,norm_mul,norm_mul,norm_inv,Complex.norm_natCast,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (hp a),show ‖(4:ℂ)‖ = 4 by norm_num]
    simpa only [div_eq_mul_inv,mul_right_comm,p] using hh
  refine ⟨y,s,W,hy,⟨hm,fun i j => ?_,fun q hq hv i => ?_⟩,ha.mono fun _ h => ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1⟩⟩
  · apply moderate_of_square
    apply (hC.mul hu' (hm i)).of_norm_le
    simpa only [polyDiff_X,eval_X,Matrix.col_apply] using hb _ (lowHeight_X hu.2 i) j
  exact Negligible.of_pow hu' (k := 2) ((hC.mul_negligible hu' hv).of_norm_le (hb q hq i))


end
end ZilberPink.Coordinates.ProjectiveModel
