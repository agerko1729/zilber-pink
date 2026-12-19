import ZilberPink.CrossingFrame
import ZilberPink.ACIEscape

/-!
# Distortion of peripheral actions at a crossing

The height in a coordinate half-plane controls arbitrarily
long finite runs of powers independently of all the
remaining coordinates. Hence a cluster period forces
each peripheral action to have finite order.
-/

namespace ZilberPink.Coordinates.Variation

open Set Filter PuncturedCube DiskMetric Energy.Hermitian.EndCover
open scoped Topology

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n d r : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r) {f : Vec d → X} (h : PuncturedCube.Holomorphic M f)
    {z : X} {Γ : Subgroup (RationalChange r)} (hΓ : V.monodromyGroup z ≤ Γ)
    (η : Path (h.expMap (base d)) (M.point z))

theorem cube_metric_run (i : Fin d) (N : ℕ) :
    ∀ᶠ t in 𝓝[region d] 0, ∃ H : Mat r, ∃ hH : Polarized V.weight V.label (V.Q z) H,
      PolarizedQuotient.mk Γ ⟨H,hH.mem_polarizedFrames⟩ = V.polarizedPeriodMap hΓ (M.point (f t)) ∧
      ∀ m ≤ N, ∀ v, star v = v → sq V.weight V.label (V.Q z) H ((V.cubeTurn h η i ^ m).l.mulVec v) ≤
        5/4 * sq V.weight V.label (V.Q z) H v := by
  let T := V.cubeTurn h η i
  obtain ⟨b,hb,hbd⟩ := exists_height V.weight V.label PuncturedCube.stride N
  filter_upwards [self_mem_nhdsWithin,(eventually_high (b := b) i).filter_mono nhdsWithin_le_nhds] with t ht hhi
  let q := logScale 1 t
  have hq : exp q.val = t := (exp_logScale Nat.zero_lt_one ht).trans (funext fun _ => pow_one _)
  let s := origin q i
  have hs := hhi q hq
  have hu : s ∈ upper := hb.trans hs
  let H := V.cubeFrame h η ∘ liftLine q i
  have ha := V.horizontal_cubeFrame h η q i
  have hH : Polarized V.weight V.label (V.Q z) (H s) := (ha s hu).1
  refine ⟨H s,hH,?_,fun m hm v hv => ?_⟩
  · have he : h.expMap q = M.point (f t) := congrArg (M.point ∘ f) hq
    obtain ⟨δ,hδ⟩ := V.cubeMark_reached h η q
    let γ := δ.cast he.symm rfl
    have heq : H s = (V.transportedFrame γ).val := by
      change V.cubeFrame h η (liftLine q i (origin q i)) = (V.transportChange γ).l * V.H (f t) (f t)
      rw [liftLine_origin,cubeFrame,he,M.value_point,V.transportChange_eq_of_same γ δ (fun _ => rfl),hδ]
    apply PolarizedQuotient.forget_injective Γ
    rw [V.forget_polarizedPeriodMap,M.value_point,V.chosenPeriodMap_eq_class hΓ γ]
    exact congrArg (flagClass V.label Γ) (Subtype.ext heq)
  let y := s + ((m*PuncturedCube.stride : ℝ) : ℂ)
  have hy : y ∈ upper := shift_upper hu _
  have he : H s = (T^m).l * H y := by
    change V.cubeFrame h η (liftLine q i s) = _
    rw [line_shift q i m hu,V.cubeFrame_shift]
    rfl
  obtain ⟨δ,hδ⟩ := (V.monodromyGroup z).pow_mem (V.cubeTurn_monodromy h η i) m
  have hc : T^m ∈ integralFlagTransports V.label (V.Q z) (V.Q z) (H y) (H s) := by
    refine ⟨hδ ▸ V.transportChange_integral δ,hδ ▸ V.transportChange_isometry δ,?_⟩
    intro p
    rw [he]
    exact (columnSpace_mul ..).symm
  exact (quadratic_weilForm_transport (ha y hy).1 hH hc v).le.trans (hbd _ _ ha s hs m hm v hv)

theorem finiteTurns_of_cluster_polarizedPeriod
    (hQ : ∀ e ∈ Γ, ∀ v u, pairing (V.Q z) (e.l.mulVec v) (e.l.mulVec u) = pairing (V.Q z) v u)
    (hI : ∀ e ∈ Γ, e.integral) {b : PolarizedQuotient V.weight V.label (V.Q z) Γ}
    (hb : MapClusterPt b (𝓝[region d] 0) (V.polarizedPeriodMap hΓ ∘ M.point ∘ f)) : V.FiniteTurns h := by
  letI := M.pathConnected_points
  let η := PathConnectedSpace.somePath (h.expMap (base d)) (M.point z)
  obtain ⟨N,hN⟩ := finite_order_near hQ hI b (5/4)
  intro i
  obtain ⟨t,ht,H,hH,he,hm⟩ := ((mapClusterPt_iff_frequently.mp hb _ hN).and_eventually
    (V.cube_metric_run h hΓ η i N)).exists
  exact isOfFinOrder_of_conjugate _ _ (ht _ (hΓ (V.cubeTurn_monodromy h η i)) H hH he hm)

theorem finiteTurns_of_cluster_hodgePeriod (hs : M.Smooth) (hl : V.DomainLevel hs z Γ)
    {b : DomainQuotient Γ (V.hodgeDomain z)}
    (hb : MapClusterPt b (𝓝[region d] 0) (V.hodgePeriodMap hΓ hs ∘ M.point ∘ f)) : V.FiniteTurns h := by
  obtain ⟨P⟩ := V.exists_integralPresentation hs hΓ hl
  let W := P.lattice.variation hs
  have hh := MapClusterPt.continuousAt_comp
    (continuous_subtype_val.comp P.identification.homeo.continuous).continuousAt hb
  have he : (Subtype.val ∘ P.identification.homeo) ∘ (V.hodgePeriodMap hΓ hs ∘ M.point ∘ f) =
      W.polarizedPeriodMap (P.lattice.monodromyGroup_le hs hΓ) ∘ M.point ∘ f := by
    funext t
    exact congrArg Subtype.val (P.periodMap_eq hΓ (M.point (f t)))
  rw [he] at hh
  intro i
  have ho := W.finiteTurns_of_cluster_polarizedPeriod h _ P.isometry P.integral hh i
  let x := M.value (h.expMap (base d))
  let δ := (PathConnectedSpace.somePath (shift (Pi.single i 1) (base d)) (base d)).map h.expMap.continuous
  let γ : Path (M.point x) (M.point x) := δ.cast (h.shift _ _).symm rfl
  change IsOfFinOrder (W.transportChange δ) at ho
  change IsOfFinOrder (V.transportChange δ)
  rw [V.transportChange_eq_of_same δ γ (fun _ => rfl)]
  rw [W.transportChange_eq_of_same δ γ (fun _ => rfl)] at ho
  unfold W at ho
  rw [P.lattice.transportChange] at ho
  exact isOfFinOrder_of_conjugate _ _ ho

end ZilberPink.Coordinates.Variation
