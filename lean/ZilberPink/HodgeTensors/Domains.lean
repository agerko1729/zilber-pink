import ZilberPink.HodgeTensors.Selection
import ZilberPink.ConnectedDomain
import ZilberPink.CMGenericSection
import ZilberPink.ClosureFlagBound
import ZilberPink.BKUSpecialMaximal
import ZilberPink.SpecialCountStrata
import ZilberPink.CompactOrbits
import ZilberPink.TRGenericGroup

/-!
# Recovering the marked connected Hodge domain

## Equal flag ranks give equal connected domains

The smaller orbit is closed among polarized flags. At equal flag
rank, its local parametrizations fill neighborhoods in the larger
orbit. The argument applies to any line giving the point rank.
-/

namespace ZilberPink.Coordinates.HodgeTensors
open Set Filter
open scoped Topology Matrix.Norms.Elementwise
noncomputable section

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ} {F : Mat r}

/-- Nested rational similitude groups give the same connected domain
through a common Hodge flag if the larger has no extra flag rank. -/
theorem domain_eq_of_rank {H G : Set (Mat r)} (hH : RationalGroup H) (hG : RationalGroup G)
    (hF : Polarized w a Q F) (ht : hodgeTorus w a F ⊆ H) (hs : H ⊆ G) (hq : G ⊆ similitudeGroup Q)
    (hr : Filtered.rank (parabolicSpace a F) (lieSpace hG) ≤
      Filtered.rank (parabolicSpace a F) (lieSpace hH)) :
    genericDomain w a Q G F = genericDomain w a Q H F := by
  let S := orbitFrames a (realIdentityGroup H) F
  let T := orbitFrames a (realIdentityGroup G) F
  have hst : S ⊆ T := by
    rintro _ ⟨hd, U, hu, he⟩
    exact ⟨hd, U, JoinedIn.mono hu (fun _ hx => ⟨hs hx.1, hx.2⟩), he⟩
  let f (U : realIdentityGroup G) : polarizedFrames w a Q :=
    ⟨U.val * F, (hF.of_real_similitude_group hq U.property).mem_polarizedFrames⟩
  have hf : Continuous f := (continuous_subtype_val.mul continuous_const).subtype_mk _
  have hc : IsClopen (f ⁻¹' genericDomain w a Q H F) := by
    refine ⟨(hH.isClosed_genericDomain hF ht).preimage hf, isOpen_iff_mem_nhds.mpr fun U hu => ?_⟩
    have hC := hF.of_real_similitude_group hq U.property
    have htc := (torus_le_pointGroup w a _).trans ((hH.mem_containmentFlags_iff hC).mp
      ⟨f U, hH.genericDomain_subset_containmentLocus hF ht hu, rfl⟩)
    obtain ⟨k, ψ, hk, h₀, ha, hm, hi⟩ := hH.exists_immersed_real_orbit_germ hC htc
    change U.val * F ∈ S at hu
    rw [hH.orbitFrames_eq_of_mem_real hF.basis hu] at hm
    obtain ⟨hd, V, hv, he⟩ := hu
    rw [hH.rank_eq_on_orbitFrames hF.basis ⟨hd, V, realIdentityGroup_subset hv, he⟩] at hk
    have hψ : flagRank a ψ = k := by
      simpa only [flagRank, Vec, Module.finrank_pi, Fintype.card_fin] using LinearMap.finrank_range_of_inj hi
    have hreg := hG.regularAt_realOrbit_of_mem hF (ht.trans hs) (hst hm.self_of_nhds)
    obtain ⟨q, ha', hq₀, hsec⟩ := exists_orbitFlags_section hreg
      (AnalyticAt.pi fun i => AnalyticAt.pi (ha i)) (hm.mono fun _ h => hst h) (by omega)
    have hlim : Tendsto (fun V => (f V).val) (𝓝 U) (𝓝 (ψ 0)) := by
      rw [h₀]
      exact (continuous_subtype_val.comp hf).tendsto U
    have hq' : Tendsto q (𝓝 (ψ 0)) (𝓝 0) := by simpa only [hq₀] using ha'.continuousAt.tendsto
    filter_upwards [hlim.eventually hsec, hlim.eventually (hq'.eventually hm)] with W hW h'
    exact mem_orbitFrames_of_step_eq (f W).property.1
      (hW ⟨(f W).property.1, W.val, W.property, fun _ => rfl⟩) h'
  let e : realIdentityGroup G := ⟨1, hG.one_mem_realIdentityGroup⟩
  have he' : f e ∈ genericDomain w a Q H F := by
    change 1 * F ∈ S
    rw [one_mul]
    exact hH.mem_real_orbit_self hF.basis
  letI := isPathConnected_iff_pathConnectedSpace.mp hG.isPathConnected_realIdentityGroup
  have hall := isPreconnected_univ.subset_isClopen hc ⟨e, mem_univ e, he'⟩
  refine Subset.antisymm ?_ (fun _ hx => hst hx)
  rintro A ⟨hd, U, hU, hstep⟩
  exact mem_orbitFrames_of_step_eq hd hstep (hall (mem_univ (⟨U, hU⟩ : realIdentityGroup G)))

open PointSeparator

/-- Any integral Hodge line giving the point rank recovers the
connected domain through the marked flag. -/
theorem line_domain_of_rank {G : Set (Mat r)} (hG : RationalGroup G) (hF : Polarized w a Q F)
    (ht : hodgeTorus w a F ⊆ G) (hq : G ⊆ similitudeGroup Q)
    {m k : ℕ} {v : Tensor.Word r m k → ℂ} (hi : Tensor.IntegralVec v) (hn : v ≠ 0)
    (hv : hodgeTorus w a F ⊆ stabilizer v)
    (hr : Filtered.rank (parabolicSpace a F) (lieSpace hG ⊓ lieSpace (rational_stabilizer hi hn)) ≤
      Filtered.rank (parabolicSpace a F) (lieSpace (rational_pointGroup w a F hF.basis))) :
    genericDomain w a Q (G ∩ stabilizer v) F = genericDomain w a Q (pointGroup w a F) F := by
  let hK := hG.inter (rational_stabilizer hi hn)
  rw [← RationalGroup.lieSpace_inter] at hr
  exact domain_eq_of_rank (rational_pointGroup w a F hF.basis) hK hF (torus_le_pointGroup w a F)
    (pointGroup_le w a F hK (subset_inter ht hv)) (inter_subset_left.trans hq) hr

/-- At the point rank, quadratic compression gives a fourth-order
line with the full connected domain and the same rank. -/
theorem fourth_domain_of_exact (Q : Matrix (Fin r) (Fin r) ℚ) :
    ∃ C : ℕ, 0 < C ∧ ∀ {w a F} (hF : Polarized w a Q F) {G : Set (Mat r)} (hG : RationalGroup G),
      hodgeTorus w a F ⊆ G → G ⊆ similitudeGroup Q →
      ∀ {H : ℕ}, 1 ≤ H →
      let s := Filtered.rank (parabolicSpace a F) (lieSpace (rational_pointGroup w a F hF.basis))
      ShortFamily w a Q F (lieSpace hG) H s →
      ∃ (v : Tensor.Word r 4 1 → ℂ) (hi : Tensor.IntegralVec v) (hn : v ≠ 0),
        (0 < r → OrdinaryFourth v) ∧ hodgeTorus w a F ⊆ stabilizer v ∧
        (Tensor.pair 4 1 Q v v).re ≤ ((C * H^2 : ℕ) : ℝ)^2 ∧
        Filtered.rank (parabolicSpace a F) (lieSpace hG ⊓ lieSpace (rational_stabilizer hi hn)) = s ∧
        genericDomain w a Q (G ∩ stabilizer v) F = genericDomain w a Q (pointGroup w a F) F := by
  obtain ⟨C, hc, h⟩ := fourth_quadratic Q
  refine ⟨C, hc, ?_⟩
  intro w a F hF G hG ht hq H hH s hs
  obtain ⟨v, hi, hn, ho, hv, hl, hr⟩ := h hF hG hq (GradingLie.closed_lie hG) le_rfl hH hs
  refine ⟨v, hi, hn, ho, hv, hl, le_antisymm hr ?_, line_domain_of_rank hG hF ht hq hi hn hv hr⟩
  rw [← RationalGroup.lieSpace_inter]
  exact Filtered.rank_mono _ (lieSpace_mono _ _ (pointGroup_le w a F
    (hG.inter (rational_stabilizer hi hn)) (subset_inter ht hv)))

end
end ZilberPink.Coordinates.HodgeTensors

/-!
## The connected period domain of a fourth-order line

The line stabilizer inside the generic group may exceed the point
group. For the line from the full Lie projector, their real identity
components have the same orbit on the marked filtration. The component
test below uses this orbit through the specified mark.
-/

namespace ZilberPink.Coordinates.HodgeTensors
open Matrix Set GradingProjector RationalAdvance
open scoped Topology
noncomputable section
variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ} {F : Mat r}

variable {B : ModelObj} (V : Variation B.M r) (z : B.X)
local notation "G" => V.genericGroup z
local notation "W" => Tensor.Word r 4 1

/-- At any generic mark and along any path to the reference fiber,
one integral line gives the full connected Hodge domain. -/
theorem fourth_placed_domain :
    ∃ C : ℕ, 0 < C ∧ ∀ (Z : Subvariety B.X) (x : B.X), V.GenericByPaths Z x →
      ∀ γ : Path (B.M.point x) (B.M.point z),
      let F := (V.transportedFrame γ).val
      ∃ v : W → ℂ, Tensor.IntegralVec v ∧ v ≠ 0 ∧ (0 < r → OrdinaryFourth v) ∧
        hodgeTorus V.weight V.label F ⊆ PointSeparator.stabilizer v ∧
        (Tensor.pair 4 1 (V.Q z) v v).re ≤ ((C * lieDenominator V Z : ℕ) : ℝ)^2 ∧
        genericDomain V.weight V.label (V.Q z) (G ∩ PointSeparator.stabilizer v) F =
          genericDomain V.weight V.label (V.Q z) (pointGroup V.weight V.label F) F := by
  obtain ⟨C, hc, h⟩ := fourth_of_witness (V.Q z)
  refine ⟨C, hc, ?_⟩
  intro Z x hx γ F
  obtain ⟨hx, hm⟩ := (V.genericByPaths_iff_smooth B.smooth).mp hx
  obtain ⟨d, hd, hi, he⟩ := (least_at_max V hx hm (V.gradingProjector x)).1
  obtain ⟨P, hP⟩ := transport_projector V γ (V.gradingProjector x)
  have hF := V.polarized_transportedFrame γ
  let hK := rational_pointGroup V.weight V.label F hF.basis
  let L := lieSpace hK
  let T : LieWitness V.weight V.label (V.Q z) F (lieDenominator V Z) (Filtered.rank (parabolicSpace V.label F) L) :=
    ⟨L, P, GradingLie.rational_lie hK, GradingLie.closed_lie hK, grade_mem_lie _ _ _ hF.basis,
      le_rfl, d, hd, he.le, (hP d).mp hi⟩
  obtain ⟨v, hv, hn, ho, ht, hl, hN⟩ := h hF T
  let hG := V.rational_genericGroup B.smooth z
  have hs := V.genericGroup_le_similitudeGroup B.smooth z
  exact ⟨v, hv, hn, ho, ht, hl,
    line_domain_of_rank hG hF (V.torus_transportedFrame γ) hs hv hn ht (hN hG hs)⟩

/-- The same line works at every integral isometry level containing
monodromy. Specialness is the component condition in the closed
preimage of the projected orbit through the marked filtration. -/
theorem fourth_special_component :
    ∃ C : ℕ, 0 < C ∧ ∀ (Z : Subvariety B.X) (x : B.X), V.GenericByPaths Z x →
      ∀ γ : Path (B.M.point x) (B.M.point z),
      let F := (V.transportedFrame γ).val
      ∃ v : W → ℂ, Tensor.IntegralVec v ∧ v ≠ 0 ∧ (0 < r → OrdinaryFourth v) ∧
        hodgeTorus V.weight V.label F ⊆ PointSeparator.stabilizer v ∧
        (Tensor.pair 4 1 (V.Q z) v v).re ≤ ((C * lieDenominator V Z : ℕ) : ℝ)^2 ∧
        ∀ {Γ : Subgroup (RationalChange r)} (hg : V.monodromyGroup z ≤ Γ),
          (∀ e ∈ Γ, ∀ u t, pairing (V.Q z) (e.l.mulVec u) (e.l.mulVec t) = pairing (V.Q z) u t) →
          (∀ e ∈ Γ, e.integral) →
          let A := V.periodSubdomain hg (G ∩ PointSeparator.stabilizer v) F
          IsClosed A ∧ (Z ∈ V.pathSpecial ↔ Z ∈ maximalMembers (inside A)) := by
  obtain ⟨C, hc, h⟩ := fourth_placed_domain V z
  refine ⟨C, hc, ?_⟩
  intro Z x hx γ F
  obtain ⟨v, hv, hn, ho, ht, hl, he⟩ := h Z x hx γ
  refine ⟨v, hv, hn, ho, ht, hl, ?_⟩
  intro Γ hg hQ hI A
  have ha : A = V.placedPeriodPreimage hg γ := by
    unfold A F Variation.placedPeriodPreimage Variation.periodSubdomain
    rw [he]
  rw [ha]
  exact ⟨V.isClosed_placedPeriodPreimage hg hQ hI B.smooth γ,
    V.pathSpecial_iff_maximal_placedPeriodPreimage hg hQ hI B.smooth hx γ⟩

end
end ZilberPink.Coordinates.HodgeTensors

/-!
## Finitely many preimages of connected domains at a fixed tensor cutoff

A short line in a fixed format need only define a subgroup inside
the generic group. On each stratum of the bounded tensor count,
membership in the preimage of its orbit is locally constant.
The level and the initial filtration can both vary.
-/

namespace ZilberPink.Coordinates.HodgeTensors
open Set Tensor PointSeparator
noncomputable section
variable {B : ModelObj} {r m k : ℕ} (V : Variation B.M r) (z : B.X)
local notation "G" => V.genericGroup z
local notation "g" => lieSpace (V.rational_genericGroup B.smooth z)
local notation "Q" => V.Q z

/-- All such loci are unions of components of the upper levels
of one integer-valued function. -/
private theorem finite_count_loci (c : B.X → ℕ) (hc : ∀ n : ℕ, IsClosed {x | n ≤ c x}) :
    {A : Set B.X | IsClosed A ∧ ∀ x ∈ A, B.M.Near x (fun y => c y = c x → y ∈ A)}.Finite := by
  letI := B.M.noetherian
  let O (n : ℕ) := {x | n ≤ c x}ᶜ
  have hm : Monotone O := fun _ _ h _ hx hy => hx (h.trans hy)
  have hu : univ ⊆ ⋃ n, O n := fun x _ => mem_iUnion.mpr ⟨c x + 1, Nat.not_succ_le_self _⟩
  obtain ⟨N, hN⟩ := (TopologicalSpace.NoetherianSpace.isCompact univ).elim_directed_cover
    O (fun n => (hc n).isOpen_compl) hu hm.directed_le
  have hfin := (finite_Iio N).biUnion (fun n _ => finite_maximalMembers_inside (hc n))
  refine (hfin.powerset.image locus).subset ?_
  rintro A ⟨ha, hl⟩
  have ht (x : B.X) : B.M.Near x (fun y => c y = c x → (y ∈ A ↔ x ∈ A)) := by
    by_cases hx : x ∈ A
    · exact (hl x hx).mono fun y hy he => iff_of_true (hy he) hx
    exact (B.M.near_of_isOpen ha.isOpen_compl hx).mono fun _ hy _ => iff_of_false hy hx
  have hd (x : B.X) : B.M.Near x (fun y => c y ≤ c x) :=
    (B.M.near_of_isOpen (hc (c x + 1)).isOpen_compl (Nat.not_succ_le_self _)).mono
      fun _ hy => le_of_not_gt hy
  obtain ⟨_, he⟩ := finiteLocus_inter_inside ha Subset.rfl
  refine ⟨_, ?_, he⟩
  rintro Z ⟨hz, _⟩
  obtain ⟨x, hx⟩ := Z.isIrreducible.nonempty
  have hlow : sInf (c '' (Z : Set B.X)) ≤ c x := Nat.sInf_le ⟨x, hx, rfl⟩
  have hn := hlow.trans_lt (lt_of_not_ge (hN (mem_univ x)))
  exact mem_iUnion₂.mpr ⟨_, hn, B.M.maximalMembers_of_isClosed_count_strata ha hd ht hz⟩

private theorem near_line_preimage {Γ : Subgroup (RationalChange r)} (hg : V.monodromyGroup z ≤ Γ)
    (hQ : ∀ e ∈ Γ, ∀ u v, pairing Q (e.l.mulVec u) (e.l.mulVec v) = pairing Q u v)
    (hI : ∀ e ∈ Γ, e.integral) (hN : ∀ e ∈ Γ, MapsTo e.act G G)
    {F : Mat r} (hF : Polarized V.weight V.label Q F) {v : Word r m k → ℂ} (hi : IntegralVec v)
    (hn : v ≠ 0) (ht : hodgeTorus V.weight V.label F ⊆ G ∩ stabilizer v)
    {K : ℕ} (hK : (Tensor.pair m k Q v v).re ≤ (K : ℝ)) (x : B.X)
    (hx : x ∈ V.periodSubdomain hg (G ∩ stabilizer v) F) :
    B.M.Near x (fun y => (V.tensorVariation m k).classCount K y = (V.tensorVariation m k).classCount K x →
      y ∈ V.periodSubdomain hg (G ∩ stabilizer v) F) := by
  let hS := rational_stabilizer hi hn
  let hG := (V.rational_genericGroup B.smooth z).inter hS
  let D := detector hi hn
  have hv := ht.trans inter_subset_right
  have hb : Twist.Supported V.weight v := Twist.supported_of_balanced hF.basis (D.balanced_of_torus hF hv)
  have hk : (pairing (Twist.liftRep m k V.weight Q)
      (Twist.proj m k V.weight v) (Twist.proj m k V.weight v)).re ≤ (K : ℝ) := by
    rw [Twist.pairing_proj _ hb]
    exact hK
  letI := B.M.pathConnected_points
  let γ := PathConnectedSpace.somePath (B.M.point x) (B.M.point z)
  have hp := V.mem_connectedPatch x
  obtain ⟨e, he, ho⟩ := (V.mem_periodSubdomain_iff hg hQ γ hp).mp hx
  let f := e * V.transportChange γ
  have hq := V.isometry_of_level_path hQ γ he
  have hf := V.mapsTo_of_subdomain hG hF ht (V.covers x) f hq ho
  have ho' : f.l * V.H x x ∈ orbitFrames V.label (realIdentityGroup (stabilizer v)) F := by
    obtain ⟨hd, T, ht, hs⟩ := ho
    exact ⟨hd, T, JoinedIn.mono ht (fun _ h => ⟨h.1.2, h.2⟩), hs⟩
  have h₁ := V.near_subdomain_transport hS hF hv D hk B.smooth x
  have h₂ := V.near_real_orbit_of_subset B.smooth (V.covers x) (f.rational_preimage hG) hf
  have h₃ := (V.exists_genericGroup_near B.smooth (V.openPatch x x (V.covers x))).1
  refine (((V.open_connectedPatch B.smooth x x hp).and h₁).and (h₂.and h₃)).mono ?_
  rintro y ⟨⟨hy, hs⟩, hy', ht'⟩ hc
  have ha := (hs f (RationalChange.integral_comp (hI e he) (V.transportChange_integral γ)) hq).2 hc ho'
  have hm := V.mapsTo_of_subdomain hS hF hv (V.connectedPatch_subset x hy) f hq ha
  have hj : V.markedGroup x y ⊆ f.act ⁻¹' (G ∩ stabilizer v) := by
    intro T hT
    refine ⟨?_, hm hT⟩
    change (e.comp (V.transportChange γ)).act T ∈ G
    rw [RationalChange.comp_act]
    exact hN e he (V.transport_maps_genericGroup γ ((ht' (mem_univ _)).2 hT))
  exact (V.mem_periodSubdomain_iff hg hQ γ hy).mpr
    ⟨e, he, hG.mem_real_orbit_trans (f.mem_real_orbit_mul (fun _ h => h) (hy' hj)) ho⟩

/-- The level acts by integral isometries normalizing the generic group. -/
def NormalizingLevel (Γ : Subgroup (RationalChange r)) : Prop :=
  (∀ e ∈ Γ, ∀ u v, pairing Q (e.l.mulVec u) (e.l.mulVec v) = pairing Q u v) ∧
  (∀ e ∈ Γ, e.integral) ∧ (∀ e ∈ Γ, MapsTo e.act G G)

/-- The starting flag need not occur in the period image. -/
def linePreimages (m k H : ℕ) : Set (Set B.X) :=
  {A | ∃ (Γ : Subgroup (RationalChange r)) (hg : V.monodromyGroup z ≤ Γ), NormalizingLevel V z Γ ∧
    ∃ (F : Mat r) (v : Word r m k → ℂ), Polarized V.weight V.label Q F ∧ IntegralVec v ∧ v ≠ 0 ∧
      hodgeTorus V.weight V.label F ⊆ G ∩ stabilizer v ∧
      (Tensor.pair m k Q v v).re ≤ (H : ℝ)^2 ∧ A = V.periodSubdomain hg (G ∩ stabilizer v) F}

theorem finite_linePreimages (m k H : ℕ) : (linePreimages V z m k H).Finite := by
  let W := V.tensorVariation m k
  refine (finite_count_loci (W.classCount (H^2)) (W.isClosed_classCount B.smooth rfl _)).subset ?_
  rintro A ⟨Γ, hg, ⟨hq, hi, hn⟩, F, v, hf, hh, hv, ht, hl, rfl⟩
  let hG := (V.rational_genericGroup B.smooth z).inter (rational_stabilizer hh hv)
  exact ⟨V.isClosed_periodSubdomain hg hq hi hG hf ht B.smooth,
    near_line_preimage V z hg hq hi hn hf hh hv ht (by simpa only [Nat.cast_pow] using hl)⟩

/-- Preimages of point-group domains for which the joint tensor test
in the generic Lie algebra reaches the rank of the starting flag. -/
def exactPreimages (H : ℕ) : Set (Set B.X) :=
  {A | ∃ (Γ : Subgroup (RationalChange r)) (hg : V.monodromyGroup z ≤ Γ), NormalizingLevel V z Γ ∧
    ∃ (F : Mat r) (hF : Polarized V.weight V.label Q F), hodgeTorus V.weight V.label F ⊆ G ∧
      ShortFamily V.weight V.label Q F g H
        (Filtered.rank (parabolicSpace V.label F) (lieSpace (rational_pointGroup V.weight V.label F hF.basis))) ∧
      A = V.periodSubdomain hg (pointGroup V.weight V.label F) F}

theorem finite_exactPreimages (H : ℕ) : (exactPreimages V z H).Finite := by
  obtain ⟨C, _, h⟩ := fourth_domain_of_exact (V.Q z)
  refine (finite_linePreimages V z 4 1 (C * (H + 1)^2)).subset ?_
  rintro A ⟨Γ, hg, hl, F, hF, ht, hs, rfl⟩
  obtain ⟨v, hi, hn, _, hv, hh, _, he⟩ := h hF (V.rational_genericGroup B.smooth z) ht
    (V.genericGroup_le_similitudeGroup B.smooth z) (Nat.succ_pos H) (hs.mono (Nat.le_succ H) le_rfl)
  refine ⟨Γ, hg, hl, F, v, hF, hi, hn, subset_inter ht hv, hh, ?_⟩
  unfold Variation.periodSubdomain
  rw [he]

/-- This conclusion concerns all components, without a defect test. -/
theorem finite_exact_components (H : ℕ) :
    (⋃ A ∈ exactPreimages V z H, maximalMembers (inside A)).Finite := by
  letI := B.M.noetherian
  refine (finite_exactPreimages V z H).biUnion ?_
  rintro A ⟨Γ, hg, ⟨hq, hi, _⟩, F, hF, _, _, rfl⟩
  exact finite_maximalMembers_inside (V.isClosed_periodSubdomain hg hq hi
    (rational_pointGroup _ _ _ hF.basis) hF (torus_le_pointGroup _ _ _) B.smooth)

theorem finite_short_special (H : ℕ) :
    {Z ∈ V.pathSpecial | ShortMember V z g H Z (V.data.a Z)}.Finite := by
  let Γ := V.monodromyGroup z
  have hl : NormalizingLevel V z Γ :=
    ⟨fun _ ⟨γ, he⟩ => he ▸ V.transportChange_isometry γ,
      fun _ ⟨γ, he⟩ => he ▸ V.transportChange_integral γ, V.monodromy_maps_genericGroup z⟩
  refine (finite_exact_components V z H).subset ?_
  rintro Z ⟨hz, x, hx, hm, γ, hs⟩
  let F := (V.transportedFrame γ).val
  have hf := V.polarized_transportedFrame γ
  have hr := (V.transportChange γ).rank_of_group_image (V.markedGroup_rational (V.covers x))
    (rational_pointGroup _ _ _ hf.basis) (V.pointGroup_transportedFrame γ).symm V.label (V.H x x)
  have ha := hr.trans (V.orbit_of_max_group_smooth B.smooth hx hm)
  have he : V.placedPeriodPreimage (show V.monodromyGroup z ≤ Γ from le_rfl) γ ∈ exactPreimages V z H :=
    ⟨Γ, le_rfl, hl, F, hf, V.torus_transportedFrame γ, hs.mono le_rfl ha.ge, rfl⟩
  exact mem_iUnion₂.mpr ⟨_, he, (V.pathSpecial_iff_maximal_placedPeriodPreimage le_rfl hl.1 hl.2.1 B.smooth
    ((V.genericByPaths_iff_smooth B.smooth).mpr ⟨hx, hm⟩) γ).mp hz⟩

end
end ZilberPink.Coordinates.HodgeTensors
