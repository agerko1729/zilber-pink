import ZilberPink.HodgeClasses.GradedTensors
import ZilberPink.HodgeTensors.Domains
import ZilberPink.HodgeTensors.Subdomains

/-!
# Counting with the special Mumford–Tate group

Use a subdomain of definition and measure codimension in the source.
A family of integral vectors in ordinary tensor powers defines the
group on the subdomain by its stabilizer in the ambient circle group.
-/

namespace ZilberPink.Coordinates.HodgeClasses
open Set HodgeTensors LinearDegree
noncomputable section
variable {B : ModelObj} {r : ℕ} (V : Variation B.M r) (z : B.X)
local notation "wt" => V.weight
local notation "typ" => V.label
local notation "Q" => V.Q z
local notation "G" => V.genericGroup z

/-- A single generic period, up to the level, lies in the complex
flag orbit. In particular a lift in any real component suffices. -/
def Placed (Z : Subvariety B.X) (Γ : Subgroup (RationalChange r)) (F : Mat r) : Prop :=
  ∃ x, V.GenericByPaths Z x ∧ ∃ (γ : Path (B.M.point x) (B.M.point z)) (e : RationalChange r),
    e ∈ Γ ∧ e.l * (V.transportedFrame γ).val ∈ orbitFrames typ (circleGroup wt typ F) F

theorem placed_of_subdomain {Z : Subvariety B.X} {Γ : Subgroup (RationalChange r)}
    (hg : V.monodromyGroup z ≤ Γ)
    (hi : ∀ e ∈ Γ, ∀ u v, pairing Q (e.l.mulVec u) (e.l.mulVec v) = pairing Q u v)
    {F : Mat r} (h : (Z : Set B.X) ⊆ V.periodSubdomain hg (circleGroup wt typ F) F) :
    Placed V z Z Γ F := by
  obtain ⟨x,hx⟩ := V.exists_genericByPaths_smooth (Z := Z) B.smooth
  letI := B.M.pathConnected_points
  let γ := PathConnectedSpace.somePath (B.M.point x) (B.M.point z)
  obtain ⟨e,he,hm⟩ := (V.mem_periodSubdomain_iff hg hi γ (V.mem_connectedPatch x)).mp (h hx.1)
  rw [RationalChange.mul_l,mul_assoc] at hm
  obtain ⟨hd,U,hU,hs⟩ := hm
  exact ⟨x,hx,γ,e,he,hd,U,realIdentityGroup_subset hU,hs⟩

/-- One generic point of the member must lift to the indicated orbit.
The connected domain through the test flag may be
larger than the domain of the member itself. -/
structure PrimalDomain (Z : Subvariety B.X) where
  level : Subgroup (RationalChange r)
  mono : V.monodromyGroup z ≤ level
  iso : ∀ e ∈ level, ∀ u v, pairing Q (e.l.mulVec u) (e.l.mulVec v) = pairing Q u v
  int : ∀ e ∈ level, e.integral
  normal : ∀ e ∈ level, MapsTo e.act G G
  A : Mat r
  hA : Polarized wt typ Q A
  generic : G = pointGroup wt typ A
  F : Mat r
  hF : Polarized wt typ Q F
  sub : circleGroup wt typ F ⊆ circleGroup wt typ A
  placed : Placed V z Z level F
  loss : sdim (whole B.X) - sdim Z < V.data.a (whole B.X) -
    Filtered.rank (parabolicSpace typ F) (lieSpace (rational_circleGroup (w := wt) (a := typ) hF.basis))
  tests : Finset (Primal r)
  detects : ∀ T ∈ circleGroup wt typ A, Primal.FixedAll tests T ↔ T ∈ circleGroup wt typ F

namespace PrimalDomain
variable {V z} {Z : Subvariety B.X} (D : PrimalDomain V z Z)

theorem balanced {v : Primal r} (hv : v ∈ D.tests) : Tensor.Balanced wt typ D.F v.lift := by
  apply (Tensor.unit_circle_fixed_iff wt typ D.hF.basis _).mp
  intro u hu
  have ht := (circleGroup_le_iff (w := wt) (a := typ) D.hF.basis (rational_circleGroup D.hF.basis)).mp Subset.rfl u hu
  exact (v.lift_fixed _).mp ((D.detects _ (D.sub ht)).mpr ht v hv)

open scoped ComplexOrder in
theorem nonneg {v : Primal r} (hv : v ∈ D.tests) : 0 ≤ (v.pair Q).re := by
  rw [← v.lift_pair]
  by_cases h : v.lift = 0
  · simp [h,Tensor.pair]
  exact (Tensor.pair_pos D.hF v.lift_integral h (D.balanced hv)).le.1

theorem short {H : ℕ} (h : ∀ v ∈ D.tests, (v.pair (integralForm Q)).re ≤ (H : ℝ)^2) :
    ShortDomain V z H Z (V.data.e (whole B.X) + sdim Z - 1) := by
  have hg := V.rational_genericGroup B.smooth z
  have hsub : pointGroup wt typ D.F ⊆ G :=
    ((circleGroup_subset_iff D.hF D.hA).mp D.sub).trans D.generic.ge
  obtain ⟨x,hx,γ,e,he,horb⟩ := D.placed
  let F := e.l * (V.transportedFrame γ).val
  have hF : Polarized wt typ Q F :=
    (V.polarized_transportedFrame γ).of_rational_isometry D.hF e (D.iso e he)
  let hp := rational_pointGroup wt typ F hF.basis
  have hp' : pointGroup wt typ F ⊆ pointGroup wt typ D.F := by
    obtain ⟨_,U,hU,hs⟩ := horb
    exact pointGroup_le_of_flag_orbit (rational_pointGroup _ _ _ D.hF.basis)
      D.hF hF (torus_le_pointGroup _ _ _) (circleGroup_le_pointGroup D.hF.basis hU)
      (fun p => (columnSpace_mul _ _ _).symm.trans (hs p).symm)
  have hc := (circleGroup_subset_iff hF D.hF).mpr hp'
  have hb' (v : Primal r) (hv : v ∈ D.tests) : Tensor.Balanced wt typ F v.lift := by
    apply (Tensor.unit_circle_fixed_iff wt typ hF.basis _).mp
    intro u hu
    have ht := (circleGroup_le_iff hF.basis (rational_circleGroup D.hF.basis)).mp hc u hu
    exact (v.lift_fixed _).mp ((D.detects _ (D.sub ht)).mpr ht v hv)
  have ha := lieSpace_mono hp hg (hp'.trans hsub) (grade_mem_lie _ _ _ hF.basis)
  refine ⟨D.level,D.mono,D.iso,D.int,D.normal,F,hF,
    (torus_le_pointGroup _ _ _).trans (hp'.trans hsub), ?_, x, hx, ?_⟩
  · let ha' := rational_circleGroup (w := wt) (a := typ) D.hA.basis
    let hf := rational_circleGroup (w := wt) (a := typ) D.hF.basis
    apply shortFamily_of_vectors hF hg (V.genericGroup_le_similitudeGroup B.smooth z)
      (u := fun i : ↥D.tests => i.val.lift) ha (fun i => i.val.lift_integral)
      (fun i => hb' _ i.property) (fun i => by rw [Primal.lift_pair]; exact h _ i.property)
    have he : lieSpace (hg.inter (rational_formIsometries Q)) = lieSpace ha' := by
      rw [lie_circle D.hA]
      exact le_antisymm (lieSpace_mono _ _ (inter_subset_inter D.generic.le Subset.rfl))
        (lieSpace_mono _ _ (inter_subset_inter D.generic.ge Subset.rfl))
    rw [he]
    have hb : lieSpace ha' ⊓ (⨅ i : ↥D.tests, lieSpace (rational_vectorStabilizer i.val.lift_integral))
        ≤ lieSpace hf := by
      intro X hg'
      have hh (t : ℝ) : expFlow X t ∈ circleGroup wt typ D.F := by
        apply (D.detects _ (ha'.expFlow_mem hg'.1 t)).mp
        intro v hv
        have ht := (Submodule.mem_iInf _).mp hg'.2 ⟨v,hv⟩
        exact (v.lift_fixed _).mpr (((rational_vectorStabilizer v.lift_integral).expFlow_mem ht t).2)
      have hh' := hf.real_deriv_mem_lie (expFlow_zero X) (Filter.Eventually.of_forall hh) (expFlow_analytic X)
      rwa [show (fun i j => deriv (fun t => expFlow X t i j) 0) = X from
        Matrix.ext fun i j => (expFlow_deriv X i j).deriv] at hh'
    refine (Filtered.rank_mono _ hb).trans ?_
    have := D.loss
    rw [hf.rank_eq_on_orbitFrames D.hF.basis (A := F) horb, Variation.source_defect_sdim]
    omega
  · apply (V.mem_periodSubdomain_iff D.mono D.iso γ (V.mem_connectedPatch x)).mpr
    refine ⟨e,he,?_⟩
    rw [RationalChange.mul_l,mul_assoc]
    change F ∈ orbitFrames typ (realIdentityGroup _) F
    exact ⟨hF.basis,1,hp.one_mem_realIdentityGroup,by simp⟩

end PrimalDomain

/-- Maximality is tested before the cutoff. For integral Q, tests of
all orders are allowed. Otherwise bound the order by R. -/
def byPairing (R q : ℕ) : Set (Subvariety B.X) :=
  {Z | (Z ∈ maximalMembers (sourceAtypical V) ∨
        Z ∈ maximalMembers (OrbitLoss.properSpecial (B := B) V)) ∧
    ∃ D : PrimalDomain V z Z, ((V.Q z).den = 1 ∨ ∀ v ∈ D.tests, v.1 ≤ R) ∧
      ∑ v ∈ D.tests, (v.pair Q).re ≤ (q : ℝ)}

theorem byPairing_subset (R q : ℕ) (hq : 1 ≤ q) :
    byPairing V z R q ⊆ sourceByDomain V z ((V.Q z).den^R * q) := by
  rintro Z ⟨hm,D,hd,h⟩
  have hp : 1 ≤ (V.Q z).den := Nat.pos_of_ne_zero (V.Q z).den_ne_zero
  have hH := one_le_mul (one_le_pow₀ (n := R) hp) hq
  have hs : ShortDomain V z ((V.Q z).den^R * q) Z (V.data.e (whole B.X) + sdim Z - 1) := by
    apply D.short
    intro v hv
    have hh := (Finset.single_le_sum (f := fun u : Primal r => (u.pair Q).re)
      (fun _ hu => D.nonneg hu) hv).trans h
    have he : (V.Q z).den^v.1 ≤ (V.Q z).den^R := by
      rcases hd with hd | hd
      · simp [hd]
      · exact pow_le_pow_right₀ hp (hd v hv)
    rw [Primal.pair_integralForm_re, ← Nat.cast_pow]
    refine (mul_le_mul (Nat.cast_le.mpr he) hh (D.nonneg hv) (by positivity)).trans ?_
    rw [← Nat.cast_mul]
    exact le_self_pow₀ (by exact_mod_cast hH) (by decide)
  exact hm.elim (fun hx => ⟨hx,hs⟩) (fun hx => sourceByDomain_of_maximal_special V z hH hx hs)

/-- No simplicity, isolation, properness or period-dimension
hypothesis is needed. The constant uses the fixed projective
embedding, the system and R. -/
theorem degree_by_pairing (R : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ q : ℕ, 1 ≤ q →
      ∃ h : (byPairing V z R q).Finite, ((h.toFinset.sum (degree B) : ℕ) : ℝ) ≤ c * (q : ℝ)^ε := by
  classical
  obtain ⟨c,hc,h⟩ := degree_source_by_domain V z hε
  let d := (V.Q z).den^R
  have hd : 1 ≤ d := one_le_pow₀ (Nat.pos_of_ne_zero (V.Q z).den_ne_zero)
  refine ⟨c * (d : ℝ)^ε, by positivity,fun q hq => ?_⟩
  have ht := h (↑(d*q) : ℝ) (by exact_mod_cast one_le_mul hd hq)
  rw [Nat.floor_natCast] at ht
  obtain ⟨hf, hb⟩ := ht
  have hs := byPairing_subset V z R q hq
  have hu := hf.subset hs
  have hi : hu.toFinset ⊆ hf.toFinset := by simpa using hs
  have he := Finset.sum_le_sum_of_subset (f := degree B) hi
  refine ⟨hu,(Nat.cast_le.mpr he).trans ?_⟩
  rwa [Nat.cast_mul,Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _), ← mul_assoc] at hb

/-- Every strict source drop admits an exact graded detector. The
degree bound is common to all members. No common bound on self-pairing is proved. -/
theorem exists_primalDomain {Z : Subvariety B.X} (h : V.data.e Z < V.data.e (whole B.X)) :
    ∃ D : PrimalDomain V z Z, Primal.Graded D.tests ∧
      ∀ v ∈ D.tests, v.1 ≤ gradedBound wt typ := by
  obtain ⟨x,hx⟩ := V.exists_genericByPaths_smooth (Z := Z) B.smooth
  obtain ⟨y,hy⟩ := V.exists_genericByPaths_smooth (Z := whole B.X) B.smooth
  letI := B.M.pathConnected_points
  let γ := PathConnectedSpace.somePath (B.M.point x) (B.M.point z)
  let δ := PathConnectedSpace.somePath (B.M.point y) (B.M.point z)
  let F := (V.transportedFrame γ).val
  let A := (V.transportedFrame δ).val
  let hf := V.polarized_transportedFrame γ
  let ha := V.polarized_transportedFrame δ
  have he := genericGroup_at_generic V hy δ
  have hb : circleGroup wt typ F ⊆ circleGroup wt typ A := by
    apply (circleGroup_subset_iff hf ha).mpr
    rw [← he]
    exact pointGroup_le _ _ _ (V.rational_genericGroup B.smooth z) (V.torus_transportedFrame γ)
  obtain ⟨s,hs,hd,hc⟩ := graded_circle_stabilizer hf
  let Γ := V.monodromyGroup z
  have hl : NormalizingLevel V z Γ :=
    ⟨fun _ ⟨k, hk⟩ => hk ▸ V.transportChange_isometry k,
      fun _ ⟨k, hk⟩ => hk ▸ V.transportChange_integral k, V.monodromy_maps_genericGroup z⟩
  refine ⟨⟨Γ,le_rfl,hl.1,hl.2.1,hl.2.2,A,ha,he,F,hf,hb,?_,?_,s,?_⟩,hs,hd⟩
  · refine ⟨x,hx,γ,1,Γ.one_mem,?_⟩
    change 1 * F ∈ orbitFrames typ (circleGroup wt typ F) F
    rw [one_mul]
    exact ⟨hf.basis,1,(rational_circleGroup hf.basis).one_mem,by simp⟩
  · have hr := (V.transportChange γ).rank_of_group_image (V.markedGroup_rational (V.covers x))
      (rational_pointGroup _ _ _ hf.basis) (V.pointGroup_transportedFrame γ).symm typ (V.H x x)
    have he' : Filtered.rank (parabolicSpace typ F) (lieSpace (rational_pointGroup wt typ F hf.basis)) =
        V.data.a Z := hr.trans (V.orbit_of_max_group_smooth B.smooth hx.1
          ((V.genericByPaths_iff_smooth B.smooth).mp hx).2)
    rw [rank_circle hf, he']
    rw [Variation.source_defect_sdim, Variation.source_defect_sdim] at h
    omega
  · intro T ht
    have hn := (rational_circleGroup ha.basis).det_ne ht
    rw [hc]
    exact ⟨fun hh => ⟨hn,hh⟩,And.right⟩

theorem iUnion_byPairing :
    (⋃ q : ℕ, byPairing V z (gradedBound wt typ) (q+1)) = maximalMembers (sourceAtypical V) := by
  ext Z
  simp only [mem_iUnion]
  constructor
  · rintro ⟨q,h⟩
    exact (byPairing_subset V z _ _ (Nat.succ_pos q) h).1
  · intro h
    obtain ⟨D,_,hd⟩ := exists_primalDomain V z h.1.2
    obtain ⟨q,hq⟩ := exists_nat_gt (∑ v ∈ D.tests, (v.pair Q).re)
    exact ⟨q,Or.inl h,D,Or.inr hd, hq.le.trans (by exact_mod_cast Nat.le_succ q)⟩

end
end ZilberPink.Coordinates.HodgeClasses
