import ZilberPink.HodgeTensors.Selection
import ZilberPink.GlobalCounts.ConjugateLines
import ZilberPink.MOChange

/-!
# Counting by Hodge tensors of unrestricted order

## Four tensor factors suffice to detect a drop

A separating rank bound requires less information than a defining
tensor for the Mumford–Tate group. A single four-fold tensor line
suffices, uniformly in the rank, weight and Hodge indices.
-/

namespace ZilberPink.Coordinates.HodgeTensors
open Matrix Set Tensor GradingProjector
noncomputable section
variable {B : ModelObj} {r : ℕ} (V : Variation B.M r) (z : B.X)
local notation "G" => lieSpace (V.rational_genericGroup B.smooth z)
local notation "Var" => Subvariety B.X

/-- One ordinary tensor in the fourth power of the fiber at the
reference point. In rank zero use the padded trivial representation.
The length uses the original polarization. -/
def FourthMember (H : ℕ) (Z : Var) (s : ℤ) : Prop :=
  ∃ x ∈ (Z : Set B.X), V.dimPointLie x = V.data.g Z ∧ ∃ γ : Path (B.M.point x) (B.M.point z),
    ∃ (v : Word r 4 1 → ℂ) (hi : IntegralVec v) (hn : v ≠ 0),
      (0 < r → OrdinaryFourth v) ∧
      hodgeTorus V.weight V.label (V.transportedFrame γ).val ⊆ PointSeparator.stabilizer v ∧
      (Tensor.pair 4 1 (V.Q z) v v).re ≤ (H : ℝ)^2 ∧
      Filtered.rank (parabolicSpace V.label (V.transportedFrame γ).val)
        (G ⊓ lieSpace (PointSeparator.rational_stabilizer hi hn)) ≤ s

variable {V z} {H H' : ℕ} {Z : Subvariety B.X} {s t : ℤ}

theorem FourthMember.mono (h : FourthMember V z H Z s) (hH : H ≤ H') (hs : s ≤ t) :
    FourthMember V z H' Z t := by
  obtain ⟨x, hx, hm, γ, v, hi, hn, ho, hv, hh, hr⟩ := h
  exact ⟨x, hx, hm, γ, v, hi, hn, ho, hv, hh.trans (by gcongr), hr.trans hs⟩

theorem FourthMember.line (h : FourthMember V z H Z s) : PointSeparator.ShortMember V z G 4 H Z s := by
  obtain ⟨x, hx, hm, γ, v, hi, hn, _, hv, hh, hr⟩ := h
  have hf := (V.polarized_transportedFrame γ).basis
  have hg := pointGroup_le _ _ _ (V.rational_genericGroup B.smooth z) (V.torus_transportedFrame γ)
  exact ⟨x, hx, hm, γ, lieSpace_mono (rational_pointGroup _ _ _ hf) _ hg (grade_mem_lie _ _ _ hf),
    4, le_rfl, 1, by decide, v, hi, hn, hv, hh, hr⟩

variable (V z)

/-- Transfer a certificate from a generic marking to the reference
without changing its denominator. -/
theorem fourth_of_cert :
    ∃ C : ℕ, ∀ (Z : Var) (x : B.X), x ∈ (Z : Set B.X) → V.dimPointLie x = V.data.g Z →
      ∀ H s, Cert V x H s → FourthMember V z (C * H) Z s := by
  obtain ⟨C, _, hC⟩ := fourth_of_witness (V.Q z)
  refine ⟨C, fun Z x hx hm H s h => ?_⟩
  letI := B.M.pathConnected_points
  let γ := PathConnectedSpace.somePath (B.M.point x) (B.M.point z)
  obtain ⟨T⟩ := h.witness
  have hF := V.polarized_transportedFrame γ
  obtain ⟨T', _⟩ := T.marked (V.transportChange γ) (V.transportChange_integral γ)
    (V.polarized x x (V.covers x)) hF (V.transportChange_isometry γ)
    (fun p => (columnSpace_mul _ _ _).symm)
  obtain ⟨v, hi, hn, ho, hv, hh, hr⟩ := hC hF T'
  exact ⟨x, hx, hm, γ, v, hi, hn, ho, hv, hh, hr _ (V.genericGroup_le_similitudeGroup B.smooth z)⟩

theorem fourth_of_cost :
    ∃ C : ℕ, ∀ (D : Set B.X) (Z : Var), Z ∈ optima V.data.e (inside D) →
      ∃ s : ℤ, FourthMember V z (C * memberCost V D Z) Z s ∧
        ∀ T ∈ inside D, Z < T → s < V.data.e T + sdim Z := by
  obtain ⟨C, h⟩ := fourth_of_cert V z
  refine ⟨C, fun D Z hZ => ?_⟩
  obtain ⟨x, hx, hm, s, ht, hs⟩ := memberCost_spec hZ
  exact ⟨s, h Z x hx hm _ s ht, hs⟩

/-- No order bound depending on the variation is needed here.
There is no uniform bound on H. -/
theorem exists_fourthMember (Z : Var) : ∃ H, FourthMember V z H Z (V.data.a Z) := by
  obtain ⟨C, h⟩ := fourth_of_cert V z
  obtain ⟨x, hx, hm⟩ := (V.group_isGreatest Z).1
  exact ⟨_, h Z x hx hm _ _ (RationalAdvance.cert V hx)⟩

/-- Simultaneous tests of arbitrary order in the generic Lie
algebra compress to one fourth-order line of length at most C H². -/
theorem fourth_of_family :
    ∃ C : ℕ, 0 < C ∧ ∀ H, 1 ≤ H → ∀ Z s, ShortMember V z G H Z s → FourthMember V z (C * H^2) Z s := by
  obtain ⟨C, hC, h⟩ := fourth_quadratic (V.Q z)
  refine ⟨C, hC, ?_⟩
  rintro H hH Z s ⟨x, hx, hm, γ, hv⟩
  let hG := V.rational_genericGroup B.smooth z
  exact ⟨x, hx, hm, γ, h (V.polarized_transportedFrame γ) hG (V.genericGroup_le_similitudeGroup B.smooth z)
    (GradingLie.closed_lie hG) le_rfl hH hv⟩

end
end ZilberPink.Coordinates.HodgeTensors

/-!
## Degree bounds from simultaneous tensor tests

The joint annihilator need only distinguish the member from larger
competitors in the input. The cutoff bounds polarized length after
clearing the polarization, with no restriction on tensor order.
-/

namespace ZilberPink.Coordinates.HodgeTensors
open Set GradingProjector LinearDegree
open private degree_change from ZilberPink.GlobalCounts.Weights
noncomputable section

variable {B : ModelObj} {r : ℕ} (V : Variation B.M r) (z : B.X)
local notation "G" => lieSpace (V.rational_genericGroup B.smooth z)
local notation "Var" => Subvariety B.X

/-- At a generic marking, the joint rank minus source dimension must
be strictly less than the source defect of each larger competitor. -/
def separated (D : Set B.X) (H : ℕ) : Set Var :=
  {Z ∈ inside D | ∃ s : ℤ, ShortMember V z G H Z s ∧
    ∀ T ∈ inside D, Z < T → s < V.data.e T + sdim Z}

theorem separated_mono (D : Set B.X) : Monotone (separated V z D) := by
  rintro H K h Z ⟨hZ, s, hs, ht⟩
  exact ⟨hZ, s, hs.mono h le_rfl, ht⟩

private theorem certificate_of_family :
    ∃ A e : ℕ, ∀ H, 1 ≤ H → ∀ Z s, ShortMember V z G H Z s →
      ∃ x ∈ (Z : Set B.X), V.dimPointLie x = V.data.g Z ∧ Cert V x (A * H^e) s := by
  have hr := GradingLie.rational_lie (V.rational_genericGroup B.smooth z)
  have hc := GradingLie.closed_lie (V.rational_genericGroup B.smooth z)
  obtain ⟨A, hA, h⟩ := fourth_of_family V z
  obtain ⟨C, f, hC⟩ := PointSeparator.certificate_of_short V z hr hc 4
  refine ⟨C * A^f, 2 * f, fun H hH Z s hs => ?_⟩
  have ht := hC _ (one_le_mul hA (one_le_pow₀ hH)) Z s (h H hH Z s hs).line
  rwa [mul_pow, ← pow_mul, ← mul_assoc] at ht

/-- At exact rank the polynomial bound applies to the full Lie projector. -/
theorem denominator_of_family_exact :
    ∃ A e : ℕ, ∀ H, 1 ≤ H → ∀ Z, ShortMember V z G H Z (V.data.a Z) →
      RationalAdvance.lieDenominator V Z ≤ A * H^e := by
  obtain ⟨A, e, h⟩ := certificate_of_family V z
  obtain ⟨C, f, hC⟩ := RationalAdvance.lieDenominator_of_exact_cert (M := B) V
  refine ⟨C * A^f, e * f, fun H hH Z hz => ?_⟩
  obtain ⟨x, hx, hm, ht⟩ := h H hH Z _ hz
  rw [← V.orbit_of_max_group_smooth B.smooth hx hm] at ht
  exact (hC hx hm ht).trans_eq (by rw [mul_pow, pow_mul, mul_assoc])

/-- The polynomial is independent of the input. -/
theorem cost_of_separated :
    ∃ A e : ℕ, ∀ H, 1 ≤ H → ∀ D, ∀ Z ∈ separated V z D H,
      Z ∈ optima V.data.e (inside D) ∧ memberCost V D Z ≤ A * H^e := by
  obtain ⟨A, e, h⟩ := certificate_of_family V z
  refine ⟨A, e, ?_⟩
  rintro H hH D Z ⟨hZ, s, hs, hd⟩
  obtain ⟨x, hx, hm, ht⟩ := h H hH Z s hs
  have hb : MemberBound V D Z (A * H^e) := ⟨x, hx, hm, s, ht, hd⟩
  exact ⟨hb.optimal hZ, hb.cost⟩

/-- Conversely, a linear multiple of the least clearing cost suffices. -/
theorem separated_of_cost :
    ∃ C : ℕ, ∀ D, ∀ Z ∈ optima V.data.e (inside D),
      Z ∈ separated V z D (C * memberCost V D Z) := by
  obtain ⟨C, h⟩ := fourth_of_cost V z
  refine ⟨(V.Q z).den^(4 * 4) * C, fun D Z hZ => ?_⟩
  obtain ⟨s, hs, ht⟩ := h D Z hZ
  rw [mul_assoc]
  have hj := shortMember_of_line hs.line
  exact ⟨hZ.1, s, hj, ht⟩

theorem iUnion_separated (D : Set B.X) :
    ⋃ H, separated V z D H = optima V.data.e (inside D) := by
  obtain ⟨A, e, h⟩ := cost_of_separated V z
  obtain ⟨C, hC⟩ := separated_of_cost V z
  exact Subset.antisymm (iUnion_subset fun H Z hZ =>
    (h (H + 1) (Nat.succ_pos H) D Z (separated_mono V z D (Nat.le_succ H) hZ)).1)
    (fun Z hZ => mem_iUnion.mpr ⟨_, hC D Z hZ⟩)

/-- Sum of degrees of separated source optima in any fixed closed input. -/
theorem degree_separated {D : Set B.X} (hD : IsClosed D) {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ H : ℝ, 1 ≤ H →
      ∃ h : (separated V z D ⌊H⌋₊).Finite, ((h.toFinset.sum (degree B) : ℕ) : ℝ) ≤ c * H^ε := by
  obtain ⟨A, e, h⟩ := cost_of_separated V z
  apply degree_change (degree_separation V hD) _ A e _ hε
  intro H hH Z hZ
  obtain ⟨ho, ht⟩ := h _ (Nat.le_floor (by simpa using hH)) D Z hZ
  refine ⟨ho, (Nat.cast_le.mpr ht).trans ?_⟩
  rw [Nat.cast_mul, Nat.cast_pow]
  gcongr
  exact Nat.floor_le (zero_le_one.trans hH)

/-! ## Maximal atypical members -/

variable {z} {Γ : Subgroup (RationalChange r)} (hg : V.monodromyGroup z ≤ Γ)
local notation "S" => V.chosenPeriodMap hg ⁻¹' V.hodgeSingular hg

/-- Separate in the whole base or inside the singular preimage. -/
def shortAtypical (H : ℕ) : Set Var :=
  maximalMembers (BKU.atypical V hg) ∩ (separated V z univ H ∪ separated V z S H)

/-- The previous numerical test on one line implies separation in the whole base. -/
theorem separated_of_numerical (b H : ℕ) :
    shortNumerical V z G b H ⊆ separated V z univ ((V.Q z).den^(b * b) * H) := by
  rintro Z ⟨hn, hs⟩
  refine ⟨subset_univ _, _, shortMember_of_line hs, fun T _ hT => ?_⟩
  have ht : V.data.δ (whole B.X) + V.data.p Z ≤ V.data.e T + sdim Z :=
    Data.numerical_gap (V.data_bounds B.smooth) hn hT
  omega

theorem shortAtypical_of_line (b H : ℕ) :
    LinearDegree.shortAtypical V hg b H ⊆ shortAtypical V hg ((V.Q z).den^(b * b) * H) := by
  rintro Z ⟨hm, h | ⟨hZ, s, hs, ht⟩⟩
  · exact ⟨hm, Or.inl (separated_of_numerical V b H h)⟩
  exact ⟨hm, Or.inr ⟨hZ, s, shortMember_of_line hs, ht⟩⟩

variable (hl : V.DomainLevel B.smooth z Γ)
include hl

/-- For a proper period map, increasing the length cutoff exhausts both
clauses of atypicality. One fourth-order line suffices for each member. -/
theorem iUnion_shortAtypical (hp : IsProperMap (V.hodgePeriodMap hg B.smooth)) :
    ⋃ H, shortAtypical V hg H = maximalMembers (BKU.atypical V hg) := by
  refine Subset.antisymm (iUnion_subset fun _ => inter_subset_left) fun Z hZ => ?_
  obtain ⟨H, h⟩ := exists_fourthMember V z Z
  exact mem_iUnion.mpr ⟨_, shortAtypical_of_line V hg 4 H
    (LinearDegree.shortAtypical_of_exact V hg hl hp hZ h.line)⟩

/-- The cutoff itself requires no properness assumption. -/
theorem degree_short_atypical {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ H : ℝ, 1 ≤ H →
      ∃ h : (shortAtypical V hg ⌊H⌋₊).Finite, ((h.toFinset.sum (degree B) : ℕ) : ℝ) ≤ c * H^ε := by
  classical
  obtain ⟨c, hc, h₁⟩ := degree_separated V z isClosed_univ hε
  obtain ⟨d, hd, h₂⟩ := degree_separated V z (V.domainGeometry B.smooth hg hl).2.1 hε
  refine ⟨c + d, add_pos hc hd, fun H hH => ?_⟩
  obtain ⟨hU, hu⟩ := h₁ H hH
  obtain ⟨hS, hs⟩ := h₂ H hH
  have h : (shortAtypical V hg ⌊H⌋₊).Finite := (hU.union hS).subset inter_subset_right
  have hi : h.toFinset ⊆ hU.toFinset ∪ hS.toFinset := fun _ hx =>
    Finset.mem_union.mpr ((h.mem_toFinset.mp hx).2.imp hU.mem_toFinset.mpr hS.mem_toFinset.mpr)
  have he := Finset.sum_union_inter (s₁ := hU.toFinset) (s₂ := hS.toFinset) (f := degree B)
  have ht : h.toFinset.sum (degree B) ≤ hU.toFinset.sum (degree B) + hS.toFinset.sum (degree B) :=
    (Finset.sum_le_sum_of_subset hi).trans ((Nat.le_add_right _ _).trans_eq he)
  exact ⟨h, (Nat.cast_le.mpr ht).trans (by rw [Nat.cast_add, add_mul]; exact add_le_add hu hs)⟩

end
end ZilberPink.Coordinates.HodgeTensors

/-!
## Two equivalent formulations of the open estimate on selected conjugates

One test uses integral tensors of arbitrary order with the cleared
polarization, the other a single fourth-order line with the given
polarization. Neither estimate is proved in general here.
-/

namespace ZilberPink.Coordinates.HodgeTensors
open Set ModelConjugation
noncomputable section
variable {B : ModelObj} {r : ℕ} (V : Variation B.M r) (z : B.X)
local notation "G" => lieSpace (V.rational_genericGroup B.smooth z)
local notation "D" => whole B.X

/-- Only the selected distinct conjugates require a witness. On an
infinite orbit the selection must include the point being tested. -/
def OrbitBound (test : ℕ → Subvariety B.X → ℤ → Prop) : Prop :=
  ∃ (S : Finset ℂ) (A k : ℕ), ∀ x, V.pointOrbitRank x < V.data.e D →
    ∃ E : Finset (Subvariety B.X), E.Nonempty ∧ (point x ∈ E ∨ (orbit B S (point x)).Finite) ∧
      ∀ Z ∈ E, Z ∈ orbit B S (point x) ∧ test ((1 + A) * (1 + E.card)^k) Z (V.data.e D - 1)

def FamilyOrbitBound := OrbitBound V (ShortMember V z G)
def FourthOrbitBound := OrbitBound V (FourthMember V z)

private theorem rescale (A k C e n : ℕ) :
    C * ((1 + A) * (1 + n)^k)^e ≤ (1 + C * (1 + A)^e) * (1 + n)^(k * e) := by
  rw [mul_pow, ← pow_mul, ← mul_assoc]
  exact Nat.mul_le_mul_right _ (Nat.le_add_left _ _)

theorem family_to_fourth (h : FamilyOrbitBound V z) : FourthOrbitBound V z := by
  obtain ⟨S, A, k, h⟩ := h
  obtain ⟨C, _, hC⟩ := fourth_of_family V z
  refine ⟨S, C * (1 + A)^2, k * 2, fun x hx => ?_⟩
  obtain ⟨E, hn, hi, hE⟩ := h x hx
  refine ⟨E, hn, hi, fun Z hZ => ?_⟩
  obtain ⟨he, ht⟩ := hE Z hZ
  have hu := hC _ (Nat.one_le_iff_ne_zero.mpr (by positivity)) _ _ ht
  exact ⟨he, hu.mono (rescale A k C 2 E.card) le_rfl⟩

theorem fourth_to_short (h : FourthOrbitBound V z) : BKU.ShortOrbitEstimate V z := by
  obtain ⟨S, A, k, h⟩ := h
  refine ⟨S, 4, A, k, fun x hx => ?_⟩
  obtain ⟨E, hn, hi, hE⟩ := h x hx
  exact ⟨E, hn, hi, fun Z hZ => ⟨(hE Z hZ).1, (hE Z hZ).2.line⟩⟩

theorem short_to_family (h : BKU.ShortOrbitEstimate V z) : FamilyOrbitBound V z := by
  obtain ⟨S, b, A, k, h⟩ := h
  let C := (V.Q z).den^(b * b)
  refine ⟨S, C * (1 + A), k, fun x hx => ?_⟩
  obtain ⟨E, hn, hi, hE⟩ := h x hx
  refine ⟨E, hn, hi, fun Z hZ => ⟨(hE Z hZ).1, ?_⟩⟩
  exact (shortMember_of_line (hE Z hZ).2).mono (by simpa using rescale A k C 1 E.card) le_rfl

end
end ZilberPink.Coordinates.HodgeTensors

namespace ZilberPink.Coordinates.BKU
open HodgeTensors

/-- Tensor order four is universal. The polynomial length bound
on the selected conjugates is the remaining arithmetic hypothesis. -/
theorem conjecture_iff_fourth_orbits : Conjecture ↔
    ∀ (B : ModelObj) (W : WeightedVariation B.M 0) (z : B.X), ArithmeticSamples.Moving W z →
      (∀ y, ∀ e ∈ W.V.monodromyGroup y, e.Principal 4) → OnlyPointDrops W.V →
      FourthOrbitBound W.V z := by
  rw [conjecture_iff_short_orbits]
  exact ⟨fun h B W z hm hl ho => family_to_fourth _ _ (short_to_family _ _ (h B W z hm hl ho)),
    fun h B W z hm hl ho => fourth_to_short _ _ (h B W z hm hl ho)⟩

/-- There is no restriction on the number or order of the joint
tensor tests under the integral polarization. -/
theorem conjecture_iff_joint_tensors : Conjecture ↔
    ∀ (B : ModelObj) (W : WeightedVariation B.M 0) (z : B.X), ArithmeticSamples.Moving W z →
      (∀ y, ∀ e ∈ W.V.monodromyGroup y, e.Principal 4) → OnlyPointDrops W.V →
      FamilyOrbitBound W.V z := by
  rw [conjecture_iff_short_orbits]
  exact ⟨fun h B W z hm hl ho => short_to_family _ _ (h B W z hm hl ho),
    fun h B W z hm hl ho => fourth_to_short _ _ (family_to_fourth _ _ (h B W z hm hl ho))⟩

end ZilberPink.Coordinates.BKU

/-!
## A short line preserved by the normalizers

After a polynomial increase of the length cutoff, the same line
works for all isometries normalizing the intermediate rational Lie
algebras. The constants are independent of the mark and path.
-/

namespace ZilberPink.Coordinates.HodgeTensors
open Matrix Set GradingProjector
open private PointSeparator.ambient_bound from ZilberPink.GlobalCounts.TensorCount
noncomputable section

variable {B : ModelObj} {r : ℕ} (V : Variation B.M r) (z : B.X)
local notation "G" => V.rational_genericGroup B.smooth

/-- Isometries normalizing every rational Lie subalgebra of the generic
Lie algebra that contains the circle grading at this point. -/
def intermediateIsometries (x : B.X) : Set (Mat r) :=
  {U ∈ formIsometries (V.Q x) | ∀ L : Submodule ℂ (Mat r), RationalSpace L → GradingLie.Closed L →
    grade V.weight V.label (V.H x x) ∈ L → L ≤ lieSpace (G x) → U ∈ normalizer L}

private theorem transport_intermediate {x : B.X} (γ : Path (B.M.point x) (B.M.point z))
    {L : Submodule ℂ (Mat r)} (hr : RationalSpace L) (hc : GradingLie.Closed L)
    (hg : grade V.weight V.label (V.transportedFrame γ).val ∈ L) (hl : L ≤ lieSpace (G z))
    {U : Mat r} (hu : U ∈ intermediateIsometries V x) :
    (V.transportChange γ).act U ∈ similitudeGroup (V.Q z) ∩ normalizer L := by
  let e := V.transportChange γ
  have hd := (e.det_act U).trans_ne hu.1.1
  constructor
  · have he : ∀ u v, pairing (V.Q z) ((e.act U).mulVec u) ((e.act U).mulVec v) = pairing (V.Q z) u v := by
      intro u v
      have hQ (a b : Vec r) : pairing (V.Q z) (e.l.mulVec a) (e.l.mulVec b) = pairing (V.Q x) a b :=
        V.transportChange_isometry γ a b
      simp only [RationalChange.act, ← mulVec_mulVec]
      rw [hQ, (pairing_isometry_iff _ _ _).mpr hu.1.2,
        ← hQ, mulVec_mulVec, mulVec_mulVec, e.lv, one_mulVec, one_mulVec]
    exact ⟨hd, 1, one_ne_zero, by rw [one_smul]; exact (pairing_isometry_iff _ _ _).mp he⟩
  let M := L.comap (sandwich e.l e.v)
  have hr' : RationalSpace M := by
    intro σ X hx
    change e.l * X.map σ * e.v ∈ L
    have h := hr σ (e.l * X * e.v) hx
    simpa only [Matrix.map_mul, e.map_l_aut, show e.v.map σ = e.v from e.reverse.map_l_aut σ] using h
  have hc' : GradingLie.Closed M := by
    intro X hx Y hy
    change (sandwich e.l e.v) (X * Y - Y * X) ∈ L
    rw [map_sub]
    change e.act (X * Y) - e.act (Y * X) ∈ L
    rw [e.act_mul, e.act_mul]
    exact hc _ hx _ hy
  have hg' : grade V.weight V.label (V.H x x) ∈ M := by
    change e.act _ ∈ L
    rwa [e.act_grade V.weight (V.polarized _ _ (V.covers x)).basis (V.polarized_transportedFrame γ).basis
      (fun p => (columnSpace_mul ..).symm)]
  have hl' : M ≤ lieSpace (G x) := by
    have hm := V.transport_maps_genericGroup γ.symm
    rw [V.transportChange_symm] at hm
    intro X hx
    exact (e.reverse_act X) ▸ e.reverse.maps_lie hm (hl hx)
  have hn := hu.2 M hr' hc' hg' hl'
  refine ⟨hd, fun X hx => ?_⟩
  have hm : e.reverse.act X ∈ M := by change e.act _ ∈ L; rwa [e.act_reverse]
  have he := hn.2 _ hm
  change e.act (U * e.reverse.act X * U⁻¹) ∈ L at he
  rwa [e.act_mul, e.act_mul, e.act_reverse, ← e.act_inv_matrix hu.1.1] at he

/-- A line of polynomial length with the requested rank bound is
stable under the transported actions of all intermediate isometries. -/
theorem fourth_invariant (r : ℕ) :
    ∃ e : ℕ, 0 < e ∧ ∀ (B : ModelObj) (V : Variation B.M r) (z : B.X), ∃ C : ℕ,
      ∀ {x : B.X} (γ : Path (B.M.point x) (B.M.point z)) {H : ℕ} {s : ℤ}, 1 ≤ H →
        let F := (V.transportedFrame γ).val
        let L := lieSpace (V.rational_genericGroup B.smooth z)
        ShortFamily V.weight V.label (V.Q z) F L H s →
        ∃ (v : Tensor.Word r 4 1 → ℂ) (hi : Tensor.IntegralVec v) (hn : v ≠ 0),
          (0 < r → OrdinaryFourth v) ∧ hodgeTorus V.weight V.label F ⊆ PointSeparator.stabilizer v ∧
          (Tensor.pair 4 1 (V.Q z) v v).re ≤ ((C * H^e : ℕ) : ℝ)^2 ∧
          Filtered.rank (parabolicSpace V.label F) (L ⊓ lieSpace (PointSeparator.rational_stabilizer hi hn)) ≤ s ∧
          MapsTo (V.transportChange γ).act (intermediateIsometries V x) (PointSeparator.stabilizer v) := by
  obtain ⟨e, he, h⟩ := witness_in_ambient r
  refine ⟨e, he, fun B V z => ?_⟩
  let M := V.rational_genericGroup B.smooth z
  have hQ := V.genericGroup_le_similitudeGroup B.smooth z
  obtain ⟨N, hN⟩ := PointSeparator.ambient_bound (w := V.weight) (a := V.label) (Q := V.Q z)
    (GradingLie.rational_lie M) (GradingLie.closed_lie M)
  obtain ⟨A, _, hA⟩ := h (V.Q z)
  obtain ⟨D, _, hD⟩ := fourth_normalizing (V.Q z)
  refine ⟨D * A * N^e, ?_⟩
  intro x γ H s hH F L hv
  have hF := V.polarized_transportedFrame γ
  obtain ⟨T, hT⟩ := hA hF M hQ le_rfl (hN F hF hv.1) hH hv
  obtain ⟨v, hi, hn, ho, ht, hl, hz⟩ := hD hF T
  refine ⟨v, hi, hn, ho, ht, ?_, ?_, ?_⟩
  · simpa only [mul_pow, mul_assoc] using hl
  · rw [show L = lieSpace M from rfl, ← RationalGroup.lieSpace_inter]
    refine (GradeProjection.rank_le_of_normalizes hF.basis T.contains T.closed ?_).trans T.rank_le
    intro X hx
    exact lie_normalizer_iff.mp (lieSpace_mono _ (rational_normalizer T.rational)
      (fun _ hy => (hz _ (hQ hy.1)).mp hy.2) hx)
  intro U hu
  have hm := transport_intermediate V z γ T.rational T.closed T.contains hT hu
  exact (hz _ hm.1).mpr hm.2

end
end ZilberPink.Coordinates.HodgeTensors
