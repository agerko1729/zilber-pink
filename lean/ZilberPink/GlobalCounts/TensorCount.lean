import ZilberPink.PointBounds.Height
import ZilberPink.MUBased
import ZilberPink.SampleOrbitRank
import ZilberPink.GlobalCounts.Weights
import ZilberPink.GlobalCounts.MemberFamilies
import ZilberPink.PointSeparatorLine
import ZilberPink.HodgeHeight.Intersections

/-!
# A single tensor line in a fixed Lie algebra

Only the filtered rank of the line stabilizer inside the given
ambient Lie space matters. That stabilizer may have larger
filtered rank than the Mumford–Tate group of the member.
-/

namespace ZilberPink.Coordinates.PointSeparator
open Matrix Tensor Set GradingProjector EndHodge
noncomputable section
variable {B : ModelObj} {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}
  {F : Mat r} {L : Submodule ℂ (Mat r)}

/-- All tensors are in the marking at the reference point. Both format
indices are bounded. The length is measured by the polarization. -/
def ShortLine (w : ℤ) (a : Fin r → ℤ) (Q : Matrix (Fin r) (Fin r) ℚ)
    (F : Mat r) (L : Submodule ℂ (Mat r)) (b H : ℕ) (s : ℤ) : Prop :=
  grade w a F ∈ L ∧ ∃ m ≤ b, ∃ k ≤ b, ∃ (v : Word r m k → ℂ) (hi : IntegralVec v) (hn : v ≠ 0),
    hodgeTorus w a F ⊆ stabilizer v ∧ (Tensor.pair m k Q v v).re ≤ (H : ℝ)^2 ∧
    Filtered.rank (parabolicSpace a F) (L ⊓ lieSpace (rational_stabilizer hi hn)) ≤ s

private theorem inf_pair (L M : Submodule ℂ (Mat r)) :
    (⨅ i : Fin 2, ![L, M] i) = L ⊓ M := by
  refine le_antisymm (le_inf (iInf_le _ 0) (iInf_le _ 1)) (le_iInf ?_)
  intro i
  fin_cases i
  · exact inf_le_left
  · exact inf_le_right

private theorem ambient_bound (hr : RationalSpace L) (hc : GradingLie.Closed L) :
    ∃ N : ℕ, ∀ F : Mat r, Polarized w a Q F → grade w a F ∈ L → BoundedLie w a Q F L N := by
  by_cases hp : Nonempty (Projector (form Q) (subspace L))
  · obtain ⟨P⟩ := hp
    obtain ⟨d, hd, hi⟩ := P.clears
    exact ⟨d.natAbs, fun _ _ hg => ⟨hr, hc, hg, P, d, hd, le_rfl, hi⟩⟩
  refine ⟨0, fun _ hF hg => ?_⟩
  obtain ⟨P, _⟩ := exists_projector_lie hF hr hc hg
  exact (hp ⟨P⟩).elim

private theorem line_bound (Q : Matrix (Fin r) (Fin r) ℚ) (b : ℕ) :
    ∃ C : ℕ, ∀ (F : Mat r) (_hF : Polarized w a Q F) (m k : ℕ), m ≤ b → k ≤ b →
      ∀ (v : Word r m k → ℂ) (hi : IntegralVec v) (hn : v ≠ 0), hodgeTorus w a F ⊆ stabilizer v →
      ∀ H : ℕ, 1 ≤ H → (Tensor.pair m k Q v v).re ≤ (H : ℝ)^2 →
      BoundedLie w a Q F (lieSpace (rational_stabilizer hi hn)) (C * H^(9 * (r * r))) := by
  classical
  let I := Fin (b + 1) × Fin (b + 1)
  choose C hC using fun i : I => Intrinsic.line_denominator_containing Q i.1.val i.2.val
  obtain ⟨A, hA⟩ := Finite.exists_le C
  refine ⟨A, fun F hF m k hm hk v hi hn hT H hH hlen => ?_⟩
  let G := rational_stabilizer hi hn
  have hr := GradingLie.rational_lie G
  have hc := GradingLie.closed_lie G
  have hg := lieSpace_mono (rational_pointGroup w a F hF.basis) G (pointGroup_le w a F G hT)
    (grade_mem_lie w a F hF.basis)
  obtain ⟨P, _⟩ := exists_projector_lie hF hr hc hg
  let i : I := (⟨m, Nat.lt_succ_of_le hm⟩, ⟨k, Nat.lt_succ_of_le hk⟩)
  obtain ⟨d, hd, hi', h⟩ := hC i hF G hT (detector hi hn) rfl rfl H hH hlen P
  exact ⟨hr, hc, hg, P, d, hd, h.trans (Nat.mul_le_mul_right _ (hA i)), hi'⟩

private theorem boundedLie_le {N M : ℕ} (h : BoundedLie w a Q F L N) (hle : N ≤ M) :
    BoundedLie w a Q F L M := by
  obtain ⟨hr, hc, hg, P, d, hd, hn, hi⟩ := h
  exact ⟨hr, hc, hg, P, d, hd, hn.trans hle, hi⟩

theorem witness_of_short (Q : Matrix (Fin r) (Fin r) ℚ) (hr : RationalSpace L) (hc : GradingLie.Closed L)
    (b : ℕ) :
    ∃ A e : ℕ, ∀ F : Mat r, Polarized w a Q F → ∀ H : ℕ, 1 ≤ H → ∀ s : ℤ, ShortLine w a Q F L b H s →
      Nonempty (LieWitness w a Q F (A * H^e) s) := by
  obtain ⟨N, hN⟩ := ambient_bound (w := w) (a := a) (Q := Q) hr hc
  obtain ⟨C, hC⟩ := line_bound (w := w) (a := a) Q b
  obtain ⟨A, e, hA⟩ := boundedLie_inf r 2
  let t := 9 * (r * r)
  let M := 1 + N + C
  refine ⟨A * M^e, t * e, fun F hF H hH s h => ?_⟩
  obtain ⟨hg, m, hm, k, hk, v, hi, hn, ht, hs, hu⟩ := h
  let G := lieSpace (rational_stabilizer hi hn)
  have hp : M ≤ M * H^t := le_mul_of_one_le_right' (one_le_pow₀ hH)
  have hd := hA hF ![L, G] (M * H^t) ((show 1 ≤ M by omega).trans hp) (by
    intro i
    fin_cases i
    · exact boundedLie_le (hN F hF hg) ((show N ≤ M by omega).trans hp)
    · exact boundedLie_le (hC F hF m k hm hk v hi hn ht H hH hs) (Nat.mul_le_mul_right _ (by omega)))
  rw [inf_pair, mul_pow, ← pow_mul, ← mul_assoc] at hd
  obtain ⟨h₁, h₂, h₃, P, h₄⟩ := hd
  exact ⟨L ⊓ G, P, h₁, h₂, h₃, hu, h₄⟩

/-- The mark must be generic in the member, and the path may vary with it. -/
def ShortMember (V : Variation B.M r) (z : B.X) (L : Submodule ℂ (Mat r))
    (b H : ℕ) (Z : Subvariety B.X) (s : ℤ) : Prop :=
  ∃ x ∈ (Z : Set B.X), V.dimPointLie x = V.data.g Z ∧ ∃ γ : Path (B.M.point x) (B.M.point z),
    ShortLine V.weight V.label (V.Q z) (V.transportedFrame γ).val L b H s

theorem certificate_of_short (V : Variation B.M r) (z : B.X) (hr : RationalSpace L) (hc : GradingLie.Closed L)
    (b : ℕ) :
    ∃ A e : ℕ, ∀ H : ℕ, 1 ≤ H → ∀ (Z : Subvariety B.X) (s : ℤ), ShortMember V z L b H Z s →
      ∃ x ∈ (Z : Set B.X), V.dimPointLie x = V.data.g Z ∧ Cert V x (A * H^e) s := by
  obtain ⟨A, e, h⟩ := witness_of_short (w := V.weight) (a := V.label) (V.Q z) hr hc b
  refine ⟨A, e, ?_⟩
  rintro H hH Z s ⟨x, hx, ha, γ, hi⟩
  obtain ⟨T⟩ := h _ (V.polarized_transportedFrame γ) H hH s hi
  have hf : ∀ p, (V.transportChange γ.symm).l.mulVec '' step V.label (V.transportedFrame γ).val p =
      step V.label (V.H x x) p := by
    rw [V.transportChange_symm]
    exact fun p => (V.transportChange γ).reverse_image (columnSpace_mul _ _ _).symm
  obtain ⟨S, _⟩ := T.marked (V.transportChange γ.symm) (V.transportChange_integral γ.symm)
    (V.polarized_transportedFrame γ) (V.polarized x x (V.covers x)) (V.transportChange_isometry γ.symm) hf
  exact ⟨x, hx, ha, _, S.P, S.rational, S.closed, S.contains, S.rank_le, S.clears⟩

theorem cost_of_short (V : Variation B.M r) (z : B.X) (hr : RationalSpace L) (hc : GradingLie.Closed L)
    (b : ℕ) :
    ∃ A e : ℕ, ∀ H : ℕ, 1 ≤ H → ∀ (Z : Subvariety B.X) (s : ℤ), ShortMember V z L b H Z s →
      ∀ D : Set B.X, (∀ W ∈ inside D, Z < W → s < V.data.e W + sdim Z) →
        MemberBound V D Z (A * H^e) := by
  obtain ⟨A, e, h⟩ := certificate_of_short V z hr hc b
  refine ⟨A, e, fun H hH Z s hs D hd => ?_⟩
  obtain ⟨x, hx, hm, ht⟩ := h H hH Z s hs
  exact ⟨x, hx, hm, s, ht, hd⟩

/-- At exact orbit rank a line even controls the full projector.
For a numerical defect drop of one, the numerical cutoff is exact. -/
theorem denominator_of_short_exact (V : Variation B.M r) (z : B.X) (hr : RationalSpace L)
    (hc : GradingLie.Closed L) (b : ℕ) :
    ∃ A e : ℕ, ∀ H : ℕ, 1 ≤ H → ∀ Z : Subvariety B.X, ShortMember V z L b H Z (V.data.a Z) →
      RationalAdvance.lieDenominator V Z ≤ A * H^e := by
  obtain ⟨A, e, h⟩ := certificate_of_short V z hr hc b
  obtain ⟨C, j, hC⟩ := RationalAdvance.lieDenominator_of_exact_cert (M := B) V
  refine ⟨C * A^j, e*j, fun H hH Z hs => ?_⟩
  obtain ⟨x, hx, hm, ht⟩ := h H hH Z _ hs
  rw [← V.orbit_of_max_group_smooth B.smooth hx hm] at ht
  exact (hC hx hm ht).trans_eq (by rw [mul_pow, pow_mul, mul_assoc])

end
end ZilberPink.Coordinates.PointSeparator

namespace ZilberPink.Coordinates.PointSeparator
open Matrix Tensor Set
noncomputable section
variable {B : ModelObj} {r : ℕ} (V : Variation B.M r) (z : B.X)
local notation "G" => lieSpace (V.rational_genericGroup B.smooth z)

/-- A single format bound works for every member. The length can depend
on the member. No polynomial bound for this length is asserted. -/
theorem exists_shortMember : ∃ b : ℕ, ∀ Z : Subvariety B.X, ∃ H : ℕ,
    ShortMember V z G b H Z (V.data.a Z) := by
  letI := B.M.pathConnected_points
  obtain ⟨m, k, hd⟩ := uniform_pointGroup_detector r (MatrixWords.characterDegree V.weight V.label)
  refine ⟨m + k, fun Z => ?_⟩
  obtain ⟨x, hx, hm⟩ := (V.group_isGreatest Z).1
  let γ := PathConnectedSpace.somePath (B.M.point x) (B.M.point z)
  let F := (V.transportedFrame γ).val
  have hb := (V.polarized_transportedFrame γ).basis
  let hM := rational_pointGroup V.weight V.label F hb
  obtain ⟨D, h₁, h₂⟩ := hd V.weight V.label le_rfl F hb
  have he : pointGroup V.weight V.label F = stabilizer D.v := Set.ext D.detects
  have hg := pointGroup_le _ _ _ (V.rational_genericGroup B.smooth z) (V.torus_transportedFrame γ)
  obtain ⟨N, hN⟩ := exists_nat_ge (Tensor.pair D.m D.k (V.Q z) D.v D.v).re
  refine ⟨N + 1, x, hx, hm, γ, lieSpace_mono hM _ hg (grade_mem_lie _ _ _ hb),
    D.m, by omega, D.k, by omega, D.v, D.integral, D.ne,
    (torus_le_pointGroup _ _ _).trans he.le, ?_, ?_⟩
  · apply hN.trans
    rw [Nat.cast_add, Nat.cast_one]
    nlinarith [sq_nonneg (N : ℝ)]
  have ha := (V.transportChange γ).rank_of_group_image (V.markedGroup_rational (V.covers x))
    hM (V.pointGroup_transportedFrame γ).symm V.label (V.H x x)
  exact (Filtered.rank_mono _ (inf_le_right.trans (lieSpace_mono _ hM he.ge))).trans
    (ha.le.trans ((V.domain_isGreatest Z).2 ⟨x, hx, rfl⟩))

variable {V z} {b H H' : ℕ} {L : Submodule ℂ (Mat r)} {Z : Subvariety B.X} {s t : ℤ}

theorem ShortMember.mono (h : ShortMember V z L b H Z s) (hk : H ≤ H') (hs : s ≤ t) :
    ShortMember V z L b H' Z t := by
  obtain ⟨x, hx, ha, γ, hg, m, hm, k, hk', v, hi, hn, ht, hlen, hr⟩ := h
  exact ⟨x, hx, ha, γ, hg, m, hm, k, hk', v, hi, hn, ht,
    hlen.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hk) _), hr.trans hs⟩

end
end ZilberPink.Coordinates.PointSeparator

/-!
## Geometric degree under a single tensor cutoff

At a maximal numerical atypical member, it suffices for the
tensor to witness numerical atypicality. Its stabilizer need
not have the rank of the member's generic Hodge group.
-/

namespace ZilberPink.Coordinates.LinearDegree
open Set GradingProjector PointSeparator
open private degree_change from ZilberPink.GlobalCounts.Weights
noncomputable section
variable {B : ModelObj} {r : ℕ} (V : Variation B.M r) (z : B.X) {L : Submodule ℂ (Mat r)}
    (hr : RationalSpace L) (hc : GradingLie.Closed L) (b : ℕ) {ε : ℝ}

include hr hc in
/-- The input, ambient Lie space and tensor format bound are fixed. The integral tensor,
its format, the generic mark and the path may all vary with the member. -/
theorem degree_of_short {D : Set B.X} (hD : IsClosed D) {F : ℕ → Set (Subvariety B.X)}
    (hf : ∀ H, ∀ Z ∈ F H, Z ∈ inside D ∧ ∃ s : ℤ,
      ShortMember V z L b H Z s ∧ ∀ W ∈ inside D, Z < W → s < V.data.e W + sdim Z)
    (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ H : ℝ, 1 ≤ H →
      ∃ h : (F ⌊H⌋₊).Finite, ((h.toFinset.sum (degree B) : ℕ) : ℝ) ≤ c * H^ε := by
  obtain ⟨A, e, h⟩ := cost_of_short V z hr hc b
  apply degree_change (degree_separation V hD) _ A e _ hε
  intro H hH Z hZ
  obtain ⟨ht, s, hs, hd⟩ := hf _ _ hZ
  have hn : 1 ≤ ⌊H⌋₊ := Nat.le_floor (by simpa using hH)
  have hb := h _ hn Z s hs D hd
  refine ⟨hb.optimal ht, (Nat.cast_le.mpr hb.cost).trans ?_⟩
  rw [Nat.cast_mul, Nat.cast_pow]
  gcongr
  exact Nat.floor_le (zero_le_one.trans hH)

/-- The cutoff tests an orbit dimension against period defect on the
base. It makes no assertion about members qualifying by singularity alone. -/
def shortNumerical (L : Submodule ℂ (Mat r)) (b H : ℕ) : Set (Subvariety B.X) :=
  {Z ∈ maximalMembers V.data.numerical |
    ShortMember V z L b H Z (V.data.δ (whole B.X) + V.data.p Z - 1)}

/-- With the ambient generic Lie algebra, one fixed format bound
suffices to exhaust the whole family as the length tends to infinity. -/
theorem exists_shortNumerical : ∃ b : ℕ, ∀ Z ∈ maximalMembers V.data.numerical,
    ∃ H : ℕ, Z ∈ shortNumerical V z (lieSpace (V.rational_genericGroup B.smooth z)) b H := by
  obtain ⟨b, hb⟩ := exists_shortMember V z
  refine ⟨b, fun Z hZ => ?_⟩
  obtain ⟨H, hH⟩ := hb Z
  have hd : V.data.a Z - V.data.p Z < V.data.δ (whole B.X) := hZ.1.2
  exact ⟨H, hZ, hH.mono le_rfl (by omega)⟩

include hr hc in
theorem degree_short_numerical (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ H : ℝ, 1 ≤ H →
      ∃ h : (shortNumerical V z L b ⌊H⌋₊).Finite,
        ((h.toFinset.sum (degree B) : ℕ) : ℝ) ≤ c * H^ε := by
  apply degree_of_short V z hr hc b (whole B.X).isClosed _ hε
  intro H Z hZ
  have h := V.data_bounds B.smooth
  refine ⟨le_whole Z, _, hZ.2, fun T _ hl => ?_⟩
  have ht : V.data.δ (whole B.X) + V.data.p Z ≤ V.data.e T + sdim Z :=
    Data.numerical_gap h hZ.1 hl
  omega

end
end ZilberPink.Coordinates.LinearDegree

/-! ## The singular preimage at a chosen level -/

namespace ZilberPink.Coordinates.LinearDegree
open Set PointSeparator
open private OrbitLoss.atypical_families from ZilberPink.Isolation.Projections
noncomputable section
variable {B : ModelObj} {r : ℕ} (V : Variation B.M r) {z : B.X} {Γ : Subgroup (RationalChange r)}
  (hg : V.monodromyGroup z ≤ Γ) (hl : V.DomainLevel B.smooth z Γ)
  (hp : IsProperMap (V.hodgePeriodMap hg B.smooth))
local notation "G" => lieSpace (V.rational_genericGroup B.smooth z)
local notation "S" => V.chosenPeriodMap hg ⁻¹' V.hodgeSingular hg
local notation "Var" => Subvariety B.X

/-- In the singular preimage separate only from larger competitors
inside that preimage. This permits witnesses even without a
numerical drop on the base. -/
def shortInSingular (b H : ℕ) : Set Var :=
  {Z ∈ inside S | ∃ s : ℤ, ShortMember V z G b H Z s ∧
    ∀ T ∈ inside S, Z < T → s < V.data.e T + sdim Z}

def shortAtypical (b H : ℕ) : Set Var :=
  maximalMembers (BKU.atypical V hg) ∩ (shortNumerical V z G b H ∪ shortInSingular V hg b H)

include hl hp in
/-- An exact-rank witness always qualifies, including for special
members qualifying by singularity alone. -/
theorem shortAtypical_of_exact {b H : ℕ} {Z : Var} (h : Z ∈ maximalMembers (BKU.atypical V hg))
    (ht : ShortMember V z G b H Z (V.data.a Z)) : Z ∈ shortAtypical V hg b H := by
  refine ⟨h, ?_⟩
  rw [OrbitLoss.atypical_families hg hl hp] at h
  rcases maximalMembers_union_subset V.data.numerical (V.data.special ∩ inside S) h with hn | hs
  · have he : V.data.a Z - V.data.p Z < V.data.δ (whole B.X) := hn.1.2
    exact Or.inl ⟨hn, ht.mono le_rfl (by omega)⟩
  have ho := Data.inside_maximal_optimal (V.data_bounds B.smooth) (inside S) hs
  refine Or.inr ⟨ho.1, _, ht, fun T hT hlt => ?_⟩
  have hi := ho.2 T hT hlt
  rw [Variation.source_defect_sdim] at hi
  omega

include hl hp in
theorem exists_shortAtypical : ∃ b : ℕ, ∀ Z ∈ maximalMembers (BKU.atypical V hg),
    ∃ H : ℕ, Z ∈ shortAtypical V hg b H := by
  obtain ⟨b, h⟩ := exists_shortMember V z
  refine ⟨b, fun Z hz => ?_⟩
  obtain ⟨H, hH⟩ := h Z
  exact ⟨H, shortAtypical_of_exact V hg hl hp hz hH⟩

include hl in
/-- The selected family satisfies a subpower bound at any
domain level. Properness enters the exhaustion theorem above. -/
theorem degree_short_atypical (b : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ H : ℝ, 1 ≤ H →
      ∃ h : (shortAtypical V hg b ⌊H⌋₊).Finite, ((h.toFinset.sum (degree B) : ℕ) : ℝ) ≤ c * H^ε := by
  classical
  have hS : IsClosed S := (V.domainGeometry B.smooth hg hl).2.1
  have hr := GradingLie.rational_lie (V.rational_genericGroup B.smooth z)
  have hc := GradingLie.closed_lie (V.rational_genericGroup B.smooth z)
  obtain ⟨c, hc', h₁⟩ := degree_short_numerical V z hr hc b hε
  obtain ⟨d, hd, h₂⟩ := degree_of_short V z hr hc b hS (F := shortInSingular V hg b)
    (fun _ _ h => h) hε
  refine ⟨c+d, add_pos hc' hd, fun H hH => ?_⟩
  obtain ⟨hN, hn⟩ := h₁ H hH
  obtain ⟨hT, ht⟩ := h₂ H hH
  have h : (shortAtypical V hg b ⌊H⌋₊).Finite := (hN.union hT).subset inter_subset_right
  have hi : h.toFinset ⊆ hN.toFinset ∪ hT.toFinset := by
    intro Z hZ
    exact Finset.mem_union.mpr ((h.mem_toFinset.mp hZ).2.imp hN.mem_toFinset.mpr hT.mem_toFinset.mpr)
  have hh := Finset.sum_le_sum_of_subset (f := degree B) hi
  have he := Finset.sum_union_inter (s₁ := hN.toFinset) (s₂ := hT.toFinset) (f := degree B)
  have hx : h.toFinset.sum (degree B) ≤ hN.toFinset.sum (degree B) + hT.toFinset.sum (degree B) :=
    hh.trans ((Nat.le_add_right _ _).trans_eq he)
  refine ⟨h, (Nat.cast_le.mpr hx).trans ?_⟩
  rw [Nat.cast_add, add_mul]
  exact add_le_add hn ht

end
end ZilberPink.Coordinates.LinearDegree
