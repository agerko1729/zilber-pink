import ZilberPink.RationalJetSingle
import ZilberPink.RestrictedJetFlags
import ZilberPink.AARHeight
import ZilberPink.ABFRank
import ZilberPink.PolarizedOrbit

/-!
# Detecting an orbit drop by mean orders

Only the tested values in the group have to factor through
the constrained parameter space. The entire chart need
not map into the generic group.
-/

namespace ZilberPink.Coordinates.Variation.ArithmeticPatch

open Filter Precision Separation Tensor MvPolynomial
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r d : ℕ} {M : ProjectiveModel X n}
    {V : Variation M r} {x : X} {L : M.ImmersedPlot (whole X) x d} (D : V.ArithmeticPatch L)

local notation "ν" => n+r*r

variable {I : Ultrafilter ℕ} {u : ℕ → ℕ} {g : ℝ} {y : ℕ → X} {z : ℕ → Vec (n+r*r)}


namespace Representative

variable {D} (P : D.Representative I u g y z)
    (hM : M.StableOverAlgebraics) (hu : 0 ≤ g ∧ Tendsto u (I : Filter ℕ) atTop)
    (hy : Tendsto (M.point ∘ y) (I : Filter ℕ) (𝓝 (M.point x)))


include hu hy in
theorem chartFlag_parameters : ∀ᶠ a in (I : Filter ℕ),
    AnalyticAt ℂ (P.jetMap a) 0 ∧ (P.jetMap a 0).det ≠ 0 ∧
    ∃ (p : Vec (Locus.dimension P.N.s) → Vec d) (S : Vec d → Mat r),
      AnalyticAt ℂ p 0 ∧ p 0 = 0 ∧ AnalyticAt ℂ S 0 ∧
      ∀ t, P.chartFlag a t = (P.jetMap a t)⁻¹ * S (p t) := by
  let k := parameter (r := r) (L := L)
  have hz := P.limit hu hy
  have ht := D.parameter_zero ▸ D.parameter_analytic.continuousAt.tendsto.comp hz
  have hd : (D.marking (D.graph x)).det ≠ 0 := by rw [D.marking_one,Matrix.det_one]; exact one_ne_zero
  filter_upwards [hz.eventually D.marking_analytic.eventually_analyticAt,
    hz.eventually ((continuous_id.matrix_det.continuousAt.comp D.marking_analytic.continuousAt).eventually_ne hd),
    hz.eventually D.parameter_analytic.eventually_analyticAt,
    ht.eventually (analyticAt_matrix D.frame.analytic).eventually_analyticAt] with a hf hi hk hS
  let C := P.N.chart a
  let v := k (z a)
  have he : P.jetMap a 0 = D.marking (z a) := congrArg D.marking C.center
  refine ⟨hf.comp_of_eq C.analytic C.center,he.symm ▸ hi,fun t => k (C.c t) - v,fun t => D.S (v+t),
    (hk.comp_of_eq C.analytic C.center).sub analyticAt_const,?_,?_,?_⟩
  · exact sub_eq_zero.mpr (congrArg _ C.center)
  · exact hS.comp_of_eq (analyticAt_const.add analyticAt_id) (add_zero v)
  intro t
  change D.residueFlag _ = _ * D.S (v + (k (C.c t) - v))
  rw [add_sub_cancel]
  exact D.residueFlag_eq _

end Representative

theorem HasWholeJetTest.orbit_drop {D : V.ArithmeticPatch L} (hj : D.HasWholeJetTest I u g y)
    (hs : M.Smooth) (hM : M.StableOverAlgebraics) (hu : 0 ≤ g ∧ Tendsto u (I : Filter ℕ) atTop)
    (hy : Tendsto (M.point ∘ y) (I : Filter ℕ) (𝓝 (M.point x)))
    {Z : ℕ → Subvariety X} {k : ℕ} (hb : ∀ᶠ a in (I : Filter ℕ), Nonempty (M.ImmersedPlot (Z a) (y a) k))
    (hh : ∀ C : ℕ, ∀ᶠ a in (I : Filter ℕ), C * V.intrinsicHeight (Z a) ≤ u a) :
    ∃ z, ∃ P : D.Representative I u g y z,
      ∀ᶠ a in (I : Filter ℕ), P.B.Y a = whole X → V.data.a (whole X) ≤ d + V.data.a (Z a) := by
  obtain ⟨z,P,hj⟩ := hj
  obtain ⟨B,hB,hb⟩ := D.exists_marked_frames hs hy hb hh
  simp only [frameValue_flagVariables] at hb
  obtain ⟨F,hF⟩ := P.chartFlag_tests hM hu hy hB (fun a => V.data.a (Z a))
    (hb.mono fun _ h => h.1) (hb.mono fun _ h => h.2.1) (hb.mono fun _ h => h.2.2)
  obtain ⟨t,ht,he,hd,hr,hm⟩ := P.chartFlag_domain hM hu hy hs
  have hG := V.markedGroup_rational ht
  have ht' := V.polarized D.i t ht
  refine ⟨z,P,?_⟩
  filter_upwards [P.jetGroup_whole hu hy,P.chartFlag_parameters hu hy,hF,hm,hj] with a hY hp hF hm hj ha
  specialize hj ha
  rw [hY ha,he] at hj
  obtain ⟨hφ,hi,p,S,hp,hp₀,hS,hU⟩ := hp
  obtain ⟨h₀,T,hT,hstep⟩ := hm
  have hpol := ht'.of_realIdentityGroup hT
  have hf := hF.self_of_nhds
  have hv := (weight_zero_iff_filtered hpol (F a).D.integral.real h₀ hstep).mpr hf.2.1
  have hH := rational_pointGroup V.weight V.label (B a) (hB a).basis
  obtain ⟨m,hm,hb⟩ := Jets.restricted_of_flag hG (F a).D hH hφ hi hp hp₀ hS (.of_forall hU)
    h₀ hpol.basis hstep hv (hF.mono fun _ h => h.2.1)
  have hk : V.data.g (whole X) ≤ m := by
    rcases hj with h | ⟨l,s,hs,h⟩
    · simp only [h,Nat.zero_le]
    by_contra! hn
    exact h.not_ge ((hm.weight_bound l s).trans (Nat.add_le_add_left (Nat.pow_le_pow_right hs hn) _))
  have hR := (hG.rank_eq_on_orbitFrames ht'.basis ⟨h₀,T,realIdentityGroup_subset hT,hstep⟩).trans hr
  change Module.finrank ℂ (lieSpace hG) = _ at hd
  rw [hR,hd] at hb
  have hle : Filtered.rank (parabolicSpace V.label (P.chartFlag a 0)) (lieSpace hH) ≤ V.data.a (Z a) := hf.2.2
  omega

theorem HasJetBounds.orbit_drop {D : V.ArithmeticPatch L} (hj : D.HasJetBounds I u g y)
    (hs : M.Smooth) (hM : M.StableOverAlgebraics) (hu : 0 ≤ g ∧ Tendsto u (I : Filter ℕ) atTop)
    (hy : Tendsto (M.point ∘ y) (I : Filter ℕ) (𝓝 (M.point x)))
    {Z : ℕ → Subvariety X} {k : ℕ} (hb : ∀ᶠ a in (I : Filter ℕ), Nonempty (M.ImmersedPlot (Z a) (y a) k))
    (hh : ∀ C : ℕ, ∀ᶠ a in (I : Filter ℕ), C * V.intrinsicHeight (Z a) ≤ u a) :
    ∃ z, ∃ P : D.Representative I u g y z,
      ∀ᶠ a in (I : Filter ℕ), P.B.Y a = whole X → V.data.a (whole X) ≤ d + V.data.a (Z a) :=
  (hj.wholeJetTest hs hM hu hy).orbit_drop hs hM hu hy hb hh

end
end ZilberPink.Coordinates.Variation.ArithmeticPatch
