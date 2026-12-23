import ZilberPink.DirichletBoundaryEnergy
import ZilberPink.DirichletMinimum
import ZilberPink.YXLocalMetric

/-!
# Local minimality follows from attaining the boundary infimum
-/

/-!
## Testing a Dirichlet minimum on a local sheet

Freeness of the deck action allows an arbitrary local
variation of a matrix representative on one sheet.
-/

namespace ZilberPink.Energy.Dirichlet.Trial

open Matrix Set Filter Hermitian Function
open scoped Topology Matrix.Norms.Frobenius ComplexOrder ContDiff
noncomputable section

variable {F Ω : Type*} [Group F] [TopologicalSpace Ω] {r : ℕ}
    {X : FlatCover F Ω} {ρ : F →* Mat r} {D : Set ℂ} (H : Trial X ρ D) (S : Sheet X)

theorem local_sheet {x : ℂ} (hx : x ∈ interior D) (hs : x ∈ S.region) :
    H.value ∘ S.lift =ᶠ[𝓝 x] H.localForm (S.lift x) := by
  have h : X.z (S.lift x) ∈ D := by rw [S.proj x hs]; exact interior_subset hx
  have ht := (S.cont x hs).continuousAt (S.open_region.mem_nhds hs)
  filter_upwards [ht.eventually (H.agrees _ h),S.open_region.mem_nhds hs,mem_interior_iff_mem_nhds.mp hx]
    with y hy hsy hdy
  rw [S.proj y hsy] at hy
  exact hy hdy

theorem density_sheet (K : FlatMetric X ρ) (hc : IsCompact D) {x : ℂ} (hx : x ∈ interior D)
    (hs : x ∈ S.region) : H.baseDensity x = Hermitian.density (H.value ∘ S.lift) x := by
  have he := S.proj x hs
  have ht := H.baseDensity_eq K hc (S.lift x) (he.symm ▸ hx)
  rw [he] at ht
  exact ht.trans (Hermitian.density_congr (H.local_sheet S hx hs)).symm

theorem value_sheet {p : Ω} (hs : X.z p ∈ S.region) (hp : X.z p ∈ D) :
    H.value p = pull (ρ (S.index p)) (H.value (S.lift (X.z p))) := by
  have h := H.equivariant (S.index p) (S.lift (X.z p)) ((S.proj _ hs).symm ▸ hp)
  rwa [(S.label_index hs).2] at h

variable {I : Set ℂ} {G : ℂ → Mat r}

structure Replacement (I : Set ℂ) (G : ℂ → Mat r) : Prop where
  closed : IsClosed I
  region : I ⊆ S.region
  inside : I ⊆ interior D
  metric : ∀ x ∈ I, MetricGerm G x
  agrees : ∀ x ∈ frontier I, G =ᶠ[𝓝 x] H.value ∘ S.lift

namespace Replacement

variable {H S} (h : H.Replacement S I G) (hd : RightDeck X)

open Classical in
def newValue (H : Trial X ρ D) (S : Sheet X) (I : Set ℂ) (G : ℂ → Mat r) (p : Ω) :=
  if X.z p ∈ I then pull (ρ (S.index p)) (G (X.z p)) else H.value p

include h in
theorem off {z : ℂ} (hz : z ∉ interior I) :
    ∀ᶠ w in 𝓝 z, ∀ p, X.z p = w → newValue H S I G p = H.value p := by
  classical
  by_cases ha : z ∈ I
  · filter_upwards [h.agrees z ⟨subset_closure ha,hz⟩] with w hw p hp
    unfold newValue
    by_cases hu : X.z p ∈ I
    · rw [if_pos hu,H.value_sheet S (h.region hu) (interior_subset (h.inside hu)),hp,hw]
      rfl
    exact if_neg hu
  filter_upwards [h.closed.isOpen_compl.mem_nhds ha] with w hw p hp
  exact if_neg (hp.symm ▸ hw)

def trial (h : H.Replacement S I G) (hd : RightDeck X) : Trial X ρ D := by
  classical
  let L := fun p => if X.z p ∈ interior I then pull (ρ (S.index p)) ∘ G else H.localForm p
  refine ⟨newValue H S I G,?_,L,?_,?_,?_⟩
  · intro p hp
    unfold newValue
    split
    · rename_i hh
      exact (h.metric _ hh).positive.self_of_nhds.conjTranspose_mul_mul_same
        (mulVec_injective_of_isUnit ((Group.isUnit (S.index p)).map ρ))
    · exact H.pos p hp
  · intro p hp
    unfold L
    split
    · rename_i hh
      have hg := (h.metric _ (interior_subset hh)).smooth.at.of_le (show (1:ℕ∞ω) ≤ ∞ by simp)
      exact (contDiffAt_const.mul hg).mul contDiffAt_const
    · exact H.smooth p hp
  · intro p hp
    have hz : Continuous X.z := continuous_subtype_val.comp X.cover.continuous
    by_cases hi : X.z p ∈ interior I
    · filter_upwards [hz.continuousAt.eventually (mem_interior_iff_mem_nhds.mp hi),
        S.index_nearby hd (h.region (interior_subset hi))] with q hq he _
      change X.z q ∈ I at hq
      simp only [newValue,L,if_pos hq,if_pos hi,he,Function.comp_apply]
    filter_upwards [hz.continuousAt.eventually (h.off hi),H.agrees p hp] with q hq hh hv
    simpa only [L,if_neg hi] using (hq q rfl).trans (hh hv)
  · intro a p hp
    have he : X.z (X.deck a p) = X.z p := congrArg Subtype.val (X.preserves a p)
    change _ = pull (ρ a) _
    rw [newValue,newValue,he]
    by_cases hi : X.z p ∈ I
    · rw [if_pos hi,if_pos hi,S.index_deck hd (h.region hi),map_mul,pull_mul]
    rw [if_neg hi,if_neg hi]
    exact H.equivariant a p hp

end Replacement
end
end ZilberPink.Energy.Dirichlet.Trial

/-! ## Comparison with local competitors -/

namespace ZilberPink.Energy.Dirichlet.Trial

open Matrix Set Filter Hermitian Function MeasureTheory Metric
open scoped Topology Matrix.Norms.Frobenius ComplexOrder
noncomputable section

variable {F Ω : Type*} [Group F] [TopologicalSpace Ω] {r : ℕ}
    {X : FlatCover F Ω} {ρ : F →* Mat r} {D I : Set ℂ} {H : Trial X ρ D} {K : FlatMetric X ρ}
    {G : ℂ → Mat r} {S : Sheet X}

theorem integrable (hc : IsCompact D) (hs : D ⊆ X.base) (hn : volume (frontier D) = 0) (hb : H.Boundary K) :
    IntegrableOn H.baseDensity D := by
  have hp (n : ℕ) : 0 < 1 / ((n:ℝ)+1) := by positivity
  exact (patched_tendsto hc hs hb hn hp tendsto_one_div_add_atTop_nhds_zero_nat).1

namespace Replacement

variable (h : H.Replacement S I G) (hd : RightDeck X)

theorem boundary (hb : H.Boundary K) : (h.trial hd).Boundary K := by
  intro p hp
  have hi : X.z p ∉ interior I := fun hx => hp.2 (h.inside (interior_subset hx))
  exact ((h.off hi).self_of_nhds p rfl).trans (hb p hp)

theorem at_lift {z : ℂ} (hz : z ∈ I) : (h.trial hd).value (S.lift z) = G z := by
  classical
  have hp := S.proj z (h.region hz)
  have hl : S.Label 1 (S.lift z) := ⟨hp.symm ▸ h.region hz,by rw [hp,hd.one]⟩
  change newValue H S I G _ = _
  simp [newValue,hp,hz,S.index_eq hd hl,pull_apply]

theorem density_off {z : ℂ} (hz : z ∉ interior I) : (h.trial hd).baseDensity z = H.baseDensity z := by
  classical
  unfold baseDensity
  split
  · rename_i he
    have hx : X.z he.choose ∉ interior I := he.choose_spec.symm ▸ hz
    have hy : (h.trial hd).localForm he.choose = H.localForm he.choose := if_neg hx
    rw [hy]
  · rfl

theorem integral_eq (K : FlatMetric X ρ) (hc : IsCompact D) (hi : IsCompact I) (hn : volume (frontier I) = 0) :
    (∫ z in I, (h.trial hd).baseDensity z) = ∫ z in I, Hermitian.density G z := by
  apply integral_congr_ae
  filter_upwards [interior_ae hi hn] with z hz
  rw [(h.trial hd).density_sheet S K hc (h.inside (interior_subset hz)) (h.region (interior_subset hz))]
  apply Hermitian.density_congr
  filter_upwards [mem_interior_iff_mem_nhds.mp hz] with y hy
  exact h.at_lift hd hy

include h hd in
theorem compare (hc : IsCompact D) (hs : D ⊆ X.base) (hn : volume (frontier D) = 0)
    (hi : IsCompact I) (hn' : volume (frontier I) = 0) (hb : H.Boundary K)
    (he : H.energy = boundaryEnergy K D) :
    (∫ z in I, Hermitian.density (H.value ∘ S.lift) z) ≤ ∫ z in I, Hermitian.density G z := by
  have hl := collar_le_energy hc hs (h.boundary hd hb) hn
  rw [← boundaryEnergy_eq K hc hs hn,← he] at hl
  have hu := h.inside.trans interior_subset
  have hp := setIntegral_diff hi.isClosed.measurableSet (integrable hc hs hn hb) hu
  have hq := setIntegral_diff hi.isClosed.measurableSet (integrable hc hs hn (h.boundary hd hb)) hu
  have ht : (∫ z in D \ I, (h.trial hd).baseDensity z) = ∫ z in D \ I, H.baseDensity z :=
    setIntegral_congr_fun (hc.isClosed.measurableSet.diff hi.isClosed.measurableSet)
      fun _ hz => h.density_off hd (fun h' => hz.2 (interior_subset h'))
  rw [hq,hp,h.integral_eq hd K hc hi hn'] at ht
  have hh : (∫ z in I, H.baseDensity z) = ∫ z in I, Hermitian.density (H.value ∘ S.lift) z :=
    setIntegral_congr_fun hi.isClosed.measurableSet fun _ hz => H.density_sheet S K hc (h.inside hz) (h.region hz)
  unfold energy at hl
  linarith only [ht,hl,hh]

end Replacement

theorem localMinimum (hd : RightDeck X) (hc : IsCompact D) (hs : D ⊆ X.base) (hn : volume (frontier D) = 0)
    (hb : H.Boundary K) (he : H.energy = boundaryEnergy K D)
    {x : ℂ} (hx : x ∈ interior D) (hy : x ∈ S.region) (hg : MetricGerm G x)
    (ha : G =ᶠ[𝓝 x] H.value ∘ S.lift) : LocalMinimum G x := by
  have hh : ∀ᶠ z in 𝓝 x, z ∈ interior D ∧ z ∈ S.region ∧ MetricGerm G z ∧ G =ᶠ[𝓝 z] H.value ∘ S.lift :=
    (isOpen_interior.eventually_mem hx).and ((S.open_region.eventually_mem hy).and
      (hg.near.and (eventually_eventually_nhds.mpr ha)))
  obtain ⟨R,hR,hr⟩ := nhds_basis_closedBall.mem_iff.mp hh
  let I := closedBall x R
  have hc' : IsCompact I := isCompact_closedBall _ _
  have hn' : volume (frontier I) = 0 := by
    exact measure_mono_null frontier_closedBall_subset_sphere (Measure.addHaar_sphere volume x R)
  refine ⟨I,hc',hn',mem_interior_iff_mem_nhds.mpr (closedBall_mem_nhds _ hR),
    fun z hz => (hr hz).2.2.1,fun A hA hG => ?_⟩
  have h : H.Replacement S I A :=
    ⟨hc'.isClosed,fun _ hz => (hr hz).2.1,fun _ hz => (hr hz).1,hA,
      fun z hz => (hG z hz).trans (hr (hc'.isClosed.frontier_subset hz)).2.2.2⟩
  refine le_trans ?_ (h.compare hd hc hs hn hc' hn' hb he)
  exact (setIntegral_congr_fun hc'.isClosed.measurableSet fun _ hz =>
    Hermitian.density_congr (hr hz).2.2.2).le

end
end ZilberPink.Energy.Dirichlet.Trial
