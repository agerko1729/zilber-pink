import ZilberPink.HodgeTensors.Members
import ZilberPink.BKUSpecialCounts
import ZilberPink.SampleOrbitRank
import ZilberPink.ClosureFlagBound
import ZilberPink.HodgeTensors.Stabilizers

/-!
# Counting by the source codimension in a subdomain

## Counting maximal special subvarieties with a strict source defect drop

The cutoff compares the joint rank with the dimension of the
member and the source defect of the base. Period dimension is unrestricted.
-/

namespace ZilberPink.Coordinates.HodgeTensors
open Set LinearDegree
noncomputable section
variable {B : ModelObj} {r : ℕ} (V : Variation B.M r) (z : B.X)
local notation "G" => lieSpace (V.rational_genericGroup B.smooth z)
local notation "E" => V.data.e (whole B.X)
local notation "Var" => Subvariety B.X

def sourceAtypical : Set Var := {Z ∈ V.pathSpecial | V.data.e Z < E}

/-- Maximality is tested before imposing the length cutoff. -/
def shortSource (H : ℕ) : Set Var :=
  {Z ∈ maximalMembers (sourceAtypical V) | ShortMember V z G H Z (E + sdim Z - 1)}

private theorem separated_of_avoid {Z : Var} {H : ℕ}
    (hm : ∀ W ∈ sourceAtypical V, ¬ Z < W)
    (hs : ShortMember V z G H Z (E + sdim Z - 1)) : Z ∈ separated V z univ H := by
  refine ⟨subset_univ _, _, hs, fun T _ hT => ?_⟩
  have h := V.data_bounds B.smooth
  obtain ⟨W, hW, ht, hg⟩ := Data.exists_special h T
  have he : E ≤ V.data.e W := le_of_not_gt fun hw =>
    hm W ⟨(V.pathSpecial_eq_smooth B.smooth).symm ▸ hW, hw⟩ (hT.trans_le ht)
  have ha := h.domain_eq ht hg.symm
  have hd := h.dim_lt.monotone ht
  unfold Data.e at he ⊢
  omega

theorem separated_of_source (H : ℕ) : shortSource V z H ⊆ separated V z univ H :=
  fun _ h => separated_of_avoid V z h.1.2 h.2

/-- For a maximal proper special member, the rank test itself implies the drop. -/
theorem shortSource_of_maximal_special {Z : Var} {H : ℕ}
    (hZ : Z ∈ maximalMembers (OrbitLoss.properSpecial (B := B) V))
    (hs : ShortMember V z G H Z (E + sdim Z - 1)) : Z ∈ shortSource V z H := by
  have hm : ∀ W ∈ sourceAtypical V, ¬ Z < W := by
    rintro W ⟨hw, hd⟩
    exact hZ.2 W ⟨V.pathSpecial_eq_smooth B.smooth ▸ hw,
      lt_of_le_of_ne (le_whole W) (fun he => hd.ne (congrArg V.data.e he))⟩
  have ho : Z ∈ optima V.data.e (inside univ) := by
    rw [← iUnion_separated V z univ]
    exact mem_iUnion.mpr ⟨H, separated_of_avoid V z hm hs⟩
  exact ⟨⟨⟨(V.pathSpecial_eq_smooth B.smooth).symm ▸ hZ.1.1,
    ho.2 _ (subset_univ _) hZ.1.2⟩, hm⟩, hs⟩

theorem iUnion_shortSource : ⋃ H, shortSource V z H = maximalMembers (sourceAtypical V) := by
  refine Subset.antisymm (iUnion_subset fun _ _ h => h.1) fun Z hZ => ?_
  obtain ⟨_, h⟩ := exists_fourthMember V z Z
  have he := hZ.1.2
  rw [Variation.source_defect_sdim] at he
  exact mem_iUnion.mpr ⟨_, hZ, (shortMember_of_line h.line).mono le_rfl (by omega)⟩

theorem degree_short_source {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ H : ℝ, 1 ≤ H →
      ∃ h : (shortSource V z ⌊H⌋₊).Finite, ((h.toFinset.sum (degree B) : ℕ) : ℝ) ≤ c * H^ε := by
  classical
  obtain ⟨c, hc, ht⟩ := degree_separated V z isClosed_univ hε
  refine ⟨c, hc, fun H hH => ?_⟩
  obtain ⟨h, hb⟩ := ht H hH
  have hi := separated_of_source V z ⌊H⌋₊
  have hf := h.subset hi
  have hu : hf.toFinset ⊆ h.toFinset := fun _ hx => h.mem_toFinset.mpr (hi (hf.mem_toFinset.mp hx))
  exact ⟨hf, (Nat.cast_le.mpr (Finset.sum_le_sum_of_subset hu)).trans hb⟩

end
end ZilberPink.Coordinates.HodgeTensors

/-!
## Testing an orbit at a flag outside the period image

The rank of the quartic stabilizer inside the generic group is
constant along the point-group orbit. An integral change of marking
pulls the quartic back without changing its polarization length.
-/

namespace ZilberPink.Coordinates.HodgeTensors
open Set Tensor PointSeparator
noncomputable section
variable {r : ℕ}

theorem OrdinaryFourth.mulVec {v : Word r 4 1 → ℂ} (h : OrdinaryFourth v) (T : Mat r) :
    OrdinaryFourth ((rho 4 1 T).mulVec v) := by
  intro s hs
  obtain ⟨t, _, ht⟩ := Finset.exists_ne_zero_of_sum_ne_zero hs
  obtain ⟨hr, hv⟩ := mul_ne_zero_iff.mp ht
  obtain ⟨p, rfl⟩ := h t hv
  simp only [rho, Plucker.power, Fin.prod_univ_one, Stack.block, Tensor.act] at hr
  split at hr
  next he =>
    have hh (j : Fin 4) : ∃ i, (s 0).1 j = some i := by
      have hj := Finset.prod_ne_zero_iff.mp hr j (Finset.mem_univ j)
      cases h₀ : (s 0).1 j with
      | none => simp [pad, h₀] at hj
      | some i => exact ⟨i, rfl⟩
    choose q hq using hh
    exact ⟨q, funext fun i => by rw [Subsingleton.elim i 0]; exact Prod.ext (funext hq) he⟩
  next => exact (hr rfl).elim

variable {B : ModelObj} (V : Variation B.M r) (z : B.X)
local notation "G" => V.genericGroup z
local notation "g" => lieSpace (V.rational_genericGroup B.smooth z)

/-- A family tested at any polarized flag controls every subvariety
with a generic mark in the preimage of its projected point-group orbit. -/
theorem fourth_of_placed_family :
    ∃ C : ℕ, 0 < C ∧ ∀ {Γ : Subgroup (RationalChange r)} (hg : V.monodromyGroup z ≤ Γ),
      (∀ e ∈ Γ, ∀ u v, pairing (V.Q z) (e.l.mulVec u) (e.l.mulVec v) = pairing (V.Q z) u v) →
      (∀ e ∈ Γ, e.integral) → (∀ e ∈ Γ, MapsTo e.act G G) →
      ∀ {F H s}, Polarized V.weight V.label (V.Q z) F → hodgeTorus V.weight V.label F ⊆ G →
        1 ≤ H → ShortFamily V.weight V.label (V.Q z) F g H s →
      ∀ {Z x}, V.GenericByPaths Z x → x ∈ V.periodSubdomain hg (pointGroup V.weight V.label F) F →
        FourthMember V z (C * H^2) Z s := by
  obtain ⟨C, hc, h⟩ := fourth_quadratic (V.Q z)
  refine ⟨C, hc, ?_⟩
  intro Γ hg hQ hI hN F H s hF ht hH hs Z x hx hmem
  let hG := V.rational_genericGroup B.smooth z
  obtain ⟨v, hi, hn, ho, hv, hl, hr⟩ := h hF hG (V.genericGroup_le_similitudeGroup B.smooth z)
    (GradingLie.closed_lie hG) le_rfl hH hs
  let hK := hG.inter (rational_stabilizer hi hn)
  have hsub := pointGroup_le _ _ _ hK (subset_inter ht hv)
  letI := B.M.pathConnected_points
  let γ := PathConnectedSpace.somePath (B.M.point x) (B.M.point z)
  let A := (V.transportedFrame γ).val
  obtain ⟨e, he, hm⟩ := (V.mem_periodSubdomain_iff hg hQ γ (V.mem_connectedPatch x)).mp hmem
  rw [RationalChange.mul_l, mul_assoc] at hm
  change e.l * A ∈ orbitFrames _ _ _ at hm
  obtain ⟨hd, U, hU, hstep⟩ := hm
  have hu := hsub (realIdentityGroup_subset hU)
  have hA := (V.polarized_transportedFrame γ).of_rational_isometry hF e (hQ e he)
  have hp := pointGroup_le_of_flag_orbit hK hF hA (subset_inter ht hv) hu
    (fun p => (columnSpace_mul _ _ _).symm.trans (hstep p).symm)
  let D := detector hi hn
  let u : Word r 4 1 → ℂ := D.vector e
  have hstab (T : Mat r) : e.act T ∈ stabilizer v ↔ T ∈ stabilizer u := by
    simp only [stabilizer, mem_setOf_eq, RationalChange.det_act]
    exact and_congr_right fun _ => exists_congr fun c => and_congr_right fun _ => D.scalar_iff e T c
  have hui := D.integral_vector e (hI e he)
  have hun := D.vector_ne e
  obtain ⟨hx, hx'⟩ := (V.genericByPaths_iff_smooth B.smooth).mp hx
  refine ⟨x, hx, hx', γ, u, hui, hun, fun h => (ho h).mulVec e.v, ?_, ?_, ?_⟩
  · intro T hT
    apply (hstab T).mp
    exact (hp (e.maps_group (fun _ => (columnSpace_mul _ _ _).symm) (torus_le_pointGroup _ _ _ hT))).2
  · have heq : (rho 4 1 e.l).mulVec u = v := D.recover e
    rwa [← pair_isometry 4 1 (hQ e he), heq]
  · let hJ := hG.inter (rational_stabilizer hui hun)
    have hle : G ∩ stabilizer u ⊆ e.act ⁻¹' (G ∩ stabilizer v) :=
      fun T hT => ⟨hN e he hT.1, (hstab T).mpr hT.2⟩
    rw [← RationalGroup.lieSpace_inter] at hr ⊢
    refine (Filtered.rank_mono _ (lieSpace_mono hJ (e.rational_preimage hK) hle)).trans ?_
    rw [← e.rank_of_group_image (e.rational_preimage hK) hK
      (image_preimage_eq _ (Function.RightInverse.surjective e.act_reverse)),
      hK.rank_eq_on_orbitFrames hF.basis ⟨hd, U, hu, hstep⟩]
    exact hr

end
end ZilberPink.Coordinates.HodgeTensors

/-!
## Counting with subdomains of definition

One generic point of the member must lift into the domain through
the tested flag. That flag need not be the period of a point of the
base. The estimate is independent of the translating integral level.
-/

namespace ZilberPink.Coordinates.HodgeTensors
open Set LinearDegree
open private degree_change from ZilberPink.GlobalCounts.Weights
noncomputable section

variable {B : ModelObj} {r : ℕ} (V : Variation B.M r) (z : B.X)
local notation "Q" => V.Q z
local notation "G" => V.genericGroup z
local notation "L" => lieSpace (V.rational_genericGroup B.smooth z)
local notation "Var" => Subvariety B.X

/-- The tested flag can lie on a larger Mumford–Tate domain
than that of the member. Only its filtered rank bound matters. -/
def ShortDomain (H : ℕ) (Z : Var) (s : ℤ) : Prop :=
  ∃ (Γ : Subgroup (RationalChange r)) (hg : V.monodromyGroup z ≤ Γ),
    (∀ e ∈ Γ, ∀ u v, pairing Q (e.l.mulVec u) (e.l.mulVec v) = pairing Q u v) ∧
    (∀ e ∈ Γ, e.integral) ∧ (∀ e ∈ Γ, MapsTo e.act G G) ∧
    ∃ F : Mat r, Polarized V.weight V.label Q F ∧ hodgeTorus V.weight V.label F ⊆ G ∧
      ShortFamily V.weight V.label Q F L H s ∧
      ∃ x, V.GenericByPaths Z x ∧ x ∈ V.periodSubdomain hg (pointGroup V.weight V.label F) F

def sourceByDomain (H : ℕ) : Set Var :=
  {Z ∈ maximalMembers (sourceAtypical V) | ShortDomain V z H Z (V.data.e (whole B.X) + sdim Z - 1)}

/-- Sufficient conditions in terms of one integral vector. Inside
the ambient isometry group its stabilizer may be any subgroup of
the full point group. The source codimension must be strictly
smaller than the drop in the dimension of the orbit. -/
theorem shortDomain_of_vector {Γ : Subgroup (RationalChange r)} (hg : V.monodromyGroup z ≤ Γ)
    (hQ : ∀ e ∈ Γ, ∀ u v, pairing Q (e.l.mulVec u) (e.l.mulVec v) = pairing Q u v)
    (hI : ∀ e ∈ Γ, e.integral) (hN : ∀ e ∈ Γ, MapsTo e.act G G)
    {F : Mat r} (hf : Polarized V.weight V.label Q F) (ht : hodgeTorus V.weight V.label F ⊆ G)
    {Z : Var} (hz : (Z : Set B.X) ⊆ V.periodSubdomain hg (pointGroup V.weight V.label F) F)
    (hd : sdim (whole B.X) - sdim Z < V.data.a (whole B.X) -
      Filtered.rank (parabolicSpace V.label F) (lieSpace (rational_pointGroup V.weight V.label F hf.basis)))
    {H m k : ℕ} {v : Tensor.Word r m k → ℂ} (hi : Tensor.IntegralVec v)
    (hb : Tensor.Balanced V.weight V.label F v) (hh : (Tensor.pair m k (integralForm Q) v v).re ≤ (H : ℝ)^2)
    (hm : G ∩ formIsometries Q ∩ vectorStabilizer v ⊆ pointGroup V.weight V.label F) :
    ShortDomain V z H Z (V.data.e (whole B.X) + sdim Z - 1) := by
  obtain ⟨x, hx, he⟩ := (V.group_isGreatest Z).1
  refine ⟨Γ, hg, hQ, hI, hN, F, hf, ht, ?_, x, (V.genericByPaths_iff_smooth B.smooth).mpr ⟨hx, he⟩, hz hx⟩
  let hG := V.rational_genericGroup B.smooth z
  have hp := rational_pointGroup V.weight V.label F hf.basis
  have ha := lieSpace_mono hp hG (pointGroup_le _ _ _ hG ht) (grade_mem_lie _ _ _ hf.basis)
  apply shortFamily_of_vector hf hG (V.genericGroup_le_similitudeGroup B.smooth z) ha hi hb hh
  rw [← RationalGroup.lieSpace_inter, Variation.source_defect_sdim]
  refine (Filtered.rank_mono _ (lieSpace_mono _ hp hm)).trans ?_
  omega

theorem shortMember_of_domain :
    ∃ C : ℕ, 0 < C ∧ ∀ H, 1 ≤ H → ∀ Z s, ShortDomain V z H Z s → ShortMember V z L (C * H^2) Z s := by
  obtain ⟨C, hc, h⟩ := fourth_of_placed_family V z
  have hd : 0 < (V.Q z).den := Nat.pos_of_ne_zero (V.Q z).den_ne_zero
  refine ⟨(V.Q z).den^(4 * 4) * C, by positivity, ?_⟩
  rintro H hH Z s ⟨Γ, hg, hQ, hi, hn, F, hf, ht, hk, x, hx, hm⟩
  rw [mul_assoc]
  exact shortMember_of_line (h hg hQ hi hn hf ht hH hk hx hm).line

/-- A maximal proper special member with such a subdomain is
already maximal among those with a strict source defect drop. -/
theorem sourceByDomain_of_maximal_special {H : ℕ} (hH : 1 ≤ H) {Z : Var}
    (hz : Z ∈ maximalMembers (OrbitLoss.properSpecial (B := B) V))
    (h : ShortDomain V z H Z (V.data.e (whole B.X) + sdim Z - 1)) :
    Z ∈ sourceByDomain V z H := by
  obtain ⟨C, _, hc⟩ := shortMember_of_domain V z
  exact ⟨(shortSource_of_maximal_special V z hz (hc H hH Z _ h)).1, h⟩

/-- Maximality is tested among all source-atypical special
members, before imposing the length or subdomain conditions. -/
theorem degree_source_by_domain {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ H : ℝ, 1 ≤ H →
      ∃ h : (sourceByDomain V z ⌊H⌋₊).Finite, ((h.toFinset.sum (degree B) : ℕ) : ℝ) ≤ c * H^ε := by
  obtain ⟨C, hc, ht⟩ := shortMember_of_domain V z
  obtain ⟨A, e, ha⟩ := cost_of_separated V z
  apply degree_change (degree_separation V isClosed_univ) _ (A * C^e) (2 * e) _ hε
  rintro H hH Z ⟨hm, hd⟩
  have hh : 1 ≤ ⌊H⌋₊ := Nat.le_floor (by simpa using hH)
  have hs := separated_of_source V z _ ⟨hm, ht _ hh _ _ hd⟩
  obtain ⟨ho, hb⟩ := ha _ (one_le_mul hc (one_le_pow₀ hh)) univ Z hs
  rw [mul_pow, ← pow_mul, ← mul_assoc] at hb
  refine ⟨ho, (Nat.cast_le.mpr hb).trans ?_⟩
  rw [Nat.cast_mul, Nat.cast_pow]
  gcongr
  exact Nat.floor_le (zero_le_one.trans hH)

end
end ZilberPink.Coordinates.HodgeTensors
