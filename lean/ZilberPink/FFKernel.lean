import ZilberPink.MTVariationQuotient

/-!
# Fixed Lie kernels in local markings

The fixed subspace can depend on the patch. It must be stable
under the torus in that patch. Any extra kernel directions must
already lie in the fixed subspace modulo the flag stabilizer.
This allows a varying central kernel of type (0,0).
-/

namespace ZilberPink.Coordinates.Variation

open Filter Set Module
open scoped Topology

variable {X : Type} [TopologicalSpace X] {n r s : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r) (W : Variation M s)

/-- Pointwise strict surjection on Lie spaces. Modulo the flag
stabilizer, the kernel comes from a torus-invariant subspace K. -/
def ChartFixedProjection (i j : X) (L : Mat r →ₗ[ℂ] Mat s) (K : Submodule ℂ (Mat r)) (x : X) : Prop :=
  ∃ hi : x ∈ V.patch i, V.ChartProjection W i j L x ∧
    K ≤ V.chartLieSpace hi ⊓ L.ker ∧ V.chartLieSpace hi ⊓ L.ker ≤ K ⊔ parabolicSpace V.label (V.H i x) ∧
    ∀ z : ℂ, z ≠ 0 → ∀ A ∈ K, adjointAction V.weight V.label (V.H i x) z A ∈ K

/-- L and K are fixed in local markings. This condition on the
Lie spaces also makes sense for variations of different weights. -/
def LocalFixedProjection : Prop :=
  ∀ x, ∃ i j L K, M.Near x (V.ChartFixedProjection W i j L K)

/-- The rational Hodge quotient and its entire point Lie kernel
are fixed locally. The Hodge filtration of the kernel may vary. -/
def LocalFixedHodgeQuotient : Prop :=
  V.weight = W.weight ∧ ∀ x, ∃ (i j : X) (P : MTQuotient r s) (K : Submodule ℂ (Mat r)),
    M.Near x (fun y => ∃ h : V.ChartQuotient W i j P y, V.chartLieSpace h.1 ⊓ P.l.ker = K)

variable {V W} {x i j : X} {L : Mat r →ₗ[ℂ] Mat s} {K : Submodule ℂ (Mat r)}
    {P : MTQuotient r s}

theorem ChartQuotient.fixedProjection (h : V.ChartQuotient W i j P x) (hw : V.weight = W.weight)
    (hk : V.chartLieSpace h.1 ⊓ P.l.ker = K) : V.ChartFixedProjection W i j P.l K x := by
  refine ⟨h.1, h.projection hw, hk.ge, hk.le.trans le_sup_left, ?_⟩
  rw [← hk]
  rintro z hz A ⟨hA, h₀⟩
  have hb := (V.polarized i x h.1).basis
  have ht := torus_le_pointGroup V.weight V.label (V.H i x)
  constructor
  · exact (V.markedGroup_rational h.1).sandwich_lie (ht (torusOperator_mem _ _ _ hb hz))
      (ht (torusOperator_mem _ _ _ hb (inv_ne_zero hz)))
      (adjoint_one _ _ _ (isUnit_iff_ne_zero.mpr hb) hz) hA
  · change P.l (adjointAction _ _ _ z A) = 0
    rw [h.2.2.l_adjointAction (h.2.2.respects_lie hb hA) hz, show P.l A = 0 from h₀, map_zero]

theorem LocalFixedHodgeQuotient.quotient (h : V.LocalFixedHodgeQuotient W) : V.LocalHodgeQuotient W := by
  refine ⟨h.1, fun x => ?_⟩
  obtain ⟨i, j, P, _, hn⟩ := h.2 x
  exact ⟨i, j, P, hn.mono fun _ ⟨hq, _⟩ => hq⟩

theorem LocalFixedHodgeQuotient.fixedProjection (h : V.LocalFixedHodgeQuotient W) :
    V.LocalFixedProjection W := by
  intro x
  obtain ⟨i, j, P, K, hn⟩ := h.2 x
  exact ⟨i, j, P.l, K, hn.mono fun _ ⟨hq, hk⟩ => hq.fixedProjection h.1 hk⟩

theorem ChartFixedProjection.increment (h : V.ChartFixedProjection W i j L K x) :
    V.pointOrbitRank x - W.pointOrbitRank x = Filtered.rank (parabolicSpace V.label (V.H i x)) K := by
  obtain ⟨hi, hp, hl, hr, _⟩ := h
  let F := parabolicSpace V.label (V.H i x)
  have he : Filtered.rank F (K ⊔ F) = Filtered.rank F K := by
    unfold Filtered.rank
    rw [inf_eq_right.mpr le_sup_right]
    have hd := Submodule.finrank_sup_add_finrank_inf_eq K F
    omega
  rw [hp.increment hi]
  exact le_antisymm ((Filtered.rank_mono F hr).trans_eq he) (Filtered.rank_mono F hl)

variable [IrreducibleSpace X]

theorem near_increment_eq_of_fixed (hs : M.Smooth) (hn : M.Near x (V.ChartFixedProjection W i j L K)) :
    M.Near x (fun y => V.pointOrbitRank y - W.pointOrbitRank y = V.pointOrbitRank x - W.pointOrbitRank x) := by
  obtain ⟨A⟩ := hs.2.exists_local_plot x
  obtain ⟨ε, he, hb⟩ := Metric.mem_nhds_iff.mp
    ((A.plot.eventually_of_near (A.center.symm ▸ hn)).and A.plot.eventually_plot)
  let U := Metric.ball (0 : Vec (Order.height (whole X)).toNat) ε
  let D := V.H i ∘ A.g
  have hq (t) (ht : t ∈ U) : V.ChartFixedProjection W i j L K (A.g t) := (hb ht).1
  have hi (t) (ht : t ∈ U) : A.g t ∈ V.patch i := (hq t ht).choose
  have hd (t) (ht : t ∈ U) : (D t).det ≠ 0 := (V.polarized i _ (hi t ht)).basis
  have hc : ContinuousTorus V.weight V.label D U := fun z _ k l =>
    (V.torusOperator_analyticOnNhd (fun t ht => (hb ht).2) hi z k l).continuousOn
  obtain ⟨J⟩ := exists_weights V.label
  let N := fun t => negative V.weight (D t) J
  have hK (t) (ht : t ∈ U) (B : Mat r) (hB : B ∈ K) : N t B ∈ K := by
    obtain ⟨_, _, _, _, hstab⟩ := hq t ht
    rw [show N t B = _ from negative_apply _ _ _ _]
    exact K.sum_mem fun u _ => K.smul_mem _ (hstab (J.z u) (J.valid u) B hB)
  have h₀ : 0 ∈ U := Metric.mem_ball_self he
  apply A.near_of_eventually
  filter_upwards [Metric.ball_mem_nhds _ he] with t ht
  have h := rank_constant_of_projection K N (Metric.isConnected_ball he).isPreconnected
    (fun u hu B => negative_idempotent _ _ J (isUnit_iff_ne_zero.mpr (hd u hu)) B)
    hK (negative_continuous J hc) ht h₀
  rw [(hq t ht).increment, hn.self.increment]
  simp only [N, negative_ker J (hd t ht), negative_ker J (hd 0 h₀)] at h
  simpa only [D, Function.comp_apply, A.center] using h

end ZilberPink.Coordinates.Variation
