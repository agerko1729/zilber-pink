import ZilberPink.BranchEquations
import ZilberPink.BranchParameters
import ZilberPink.WallPlotClosed

/-! # The Jacobian threshold on a smooth compactification -/

namespace ZilberPink.Coordinates.Variation

open Filter Set ProjectiveModel DomainQuotient ComplexGerms JointCusp DomainQuotient.BranchMap
open scoped Topology
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r p : ℕ} {M : ProjectiveModel X n}
    {U : Set X} [IrreducibleSpace U] {ho : IsOpen U} (V : Variation (M.restrictOpen ho) r)
    (hs : (M.restrictOpen ho).Smooth) {z : U} {Γ : Subgroup (RationalChange r)}
    (hΓ : V.monodromyGroup z ≤ Γ)
    (hQ : ∀ e ∈ Γ, ∀ v u, pairing (V.Q z) (e.l.mulVec v) (e.l.mulVec u) = pairing (V.Q z) v u)
    (hI : ∀ e ∈ Γ, e.integral)
    {D : Set (polarizedFrames V.weight V.label (V.Q z))} [LocallyCompactSpace (DomainQuotient Γ D)]
    (hD : LocallySaturated Γ D)
    (hm : ∀ t : (M.restrictOpen ho).Points, V.polarizedPeriodMap hΓ t ∈ PolarizedQuotient.mk Γ '' D)
    (hp : p = (V.data.p (whole U)).toNat)

omit [IrreducibleSpace X] in
private theorem fill_eq (A : Set U) (x : X) : x ∈ fillOpen A ↔ x ∉ U ∨ openValue U x ∈ A := by
  by_cases hx : x ∈ U
  · rw [or_iff_right (not_not.mpr hx),openValue_eq (⟨x,hx⟩ : U)]
    exact ⟨fun h => h hx,fun h _ => h⟩
  exact iff_of_true (fun h => (hx h).elim) (Or.inl hx)

theorem isClosed_orderThreshold_of_selections (ht : M.Smooth) (hk : M.ClassicallyCompact)
    (heq : ∀ x ∉ U, ∃ (A : M.CuspChart U x) (P : V.PowerCusp (openValue U ∘ A.g))
      (η : Path ((M.restrictOpen ho).point P.center) ((M.restrictOpen ho).point z)), P.SelectionEquations η Γ) (c j : ℕ) :
    IsClosed {y | threshold c (V.periodStabilizerCount hΓ y) ((V.domainBranch hs hΓ hQ hI hD hm hp).OrderAtLeast j y)} := by
  let W := V.domainBranch hs hΓ hQ hI hD hm hp
  let b := V.periodStabilizerCount hΓ
  let S := {y | threshold c (b y) (W.OrderAtLeast j y)}
  have hj : M.PlotAnalyticSet (fillOpen S) := by
    intro d f hf
    change ZerosAt (f ⁻¹' fillOpen S) 0
    by_cases hx : f 0 ∈ U
    · have hg : (M.restrictOpen ho).Plot (openValue U ∘ f) := hf.openValue hx
      have h (a) : ZerosAt {t | a ≤ b (openValue U (f t))} 0 := V.analytic_periodStabilizerCount hΓ hQ hI a hg
      apply ((h (c+1)).union ((h c).inter (W.analytic_order hs j hg))).congr
      filter_upwards [hf.eventually_of_near (M.near_of_isOpen ho hx)] with t ht
      change openValue U (f t) ∈ S ↔ f t ∈ fillOpen S
      rw [fill_eq,or_iff_right (not_not.mpr ht)]
    obtain ⟨A,P,η,hP⟩ := heq _ hx
    obtain ⟨L⟩ := ht.2.exists_local_plot (f 0)
    obtain ⟨q,hq,h₀,he⟩ := A.exists_parameters L
    have ha : ∀ᶠ x in 𝓝 0, divisor x ≠ 0 → (M.restrictOpen ho).AnalyticSource (openValue U ∘ A.g) x :=
      by
        filter_upwards [Metric.ball_mem_nhds (0:Vec A.k × Vec A.d) zero_lt_one] with t ht hd
        exact A.open_source (mem_ball_zero_iff.mp ht) hd
    have hu := P.filled_threshold hΓ η hs hQ hI hD hm hp hP ha c j
    apply (hu.preimage (hq.plot hf) h₀).congr
    have hsmall : ∀ᶠ t in 𝓝 0, ‖q (f t)‖ < 1 :=
      (hq.plot hf).continuousAt.norm.eventually_lt continuousAt_const (by simp [h₀])
    filter_upwards [hf.eventually_of_near hq.near,hf.eventually_of_near he.near,hsmall] with t ha he ht
    have hy := he.self
    have hd : f t ∈ U ↔ divisor (q (f t)) ≠ 0 := by simpa only [hy] using (A.source _ ht).2
    change divisor (q (f t)) = 0 ∨ threshold c (b (openValue U (A.g (q (f t)))))
      (W.SourceOrder j (openValue U ∘ A.g) (q (f t))) ↔ f t ∈ fillOpen S
    rw [hy,fill_eq]
    by_cases hu : f t ∈ U
    · rw [A.order_at_parameter W hu ha he ht j]
      simp only [hu,hd.mp hu,not_true_eq_false,false_or,S,mem_setOf_eq]
    exact iff_of_true (.inl (not_ne_iff.mp (mt hd.mpr hu))) (.inl hu)
  exact (isClosed_fillOpen ho S).mp (hj.isClosed_of_projective hk.projective ht.2)

theorem genericOrders_of_selections (ht : M.Smooth) (hk : M.ClassicallyCompact)
    (heq : ∀ x ∉ U, ∃ (A : M.CuspChart U x) (P : V.PowerCusp (openValue U ∘ A.g))
      (η : Path ((M.restrictOpen ho).point P.center) ((M.restrictOpen ho).point z)), P.SelectionEquations η Γ) :
    (V.domainBranch hs hΓ hQ hI hD hm hp).GenericOrders := by
  apply (V.domainBranch hs hΓ hQ hI hD hm hp).genericOrders_of_threshold hs (V.periodStabilizerCount hΓ)
  exact V.isClosed_orderThreshold_of_selections hs hΓ hQ hI hD hm hp ht hk heq

end
end ZilberPink.Coordinates.Variation
