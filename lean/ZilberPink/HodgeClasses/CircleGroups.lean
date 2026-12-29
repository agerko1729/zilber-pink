import ZilberPink.HodgeClasses.PointStabilizers
import ZilberPink.HodgeTensors.Stabilizers

/-!
# Full and special Mumford–Tate groups and connected domains

## The group generated over the rationals by the Hodge circle

The weight-zero labels `2 * a i - w` reparametrize the unit circle
of the given Hodge torus. On endomorphisms its rational algebraic
group has the same image as the full point group.
-/

namespace ZilberPink.Coordinates.HodgeClasses
open Set
open private scalar_of_action_one from ZilberPink.HodgeClasses.PointStabilizers
variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {F T : Mat r} {Q : Matrix (Fin r) (Fin r) ℚ}

/-- The special Mumford–Tate group, given by reparametrizing the
Hodge circle as a weight-zero torus. -/
def circleGroup (w : ℤ) (a : Fin r → ℤ) (F : Mat r) : Set (Mat r) :=
  pointGroup 0 (fun i => 2 * a i - w) F

theorem rational_circleGroup (hF : F.det ≠ 0) : RationalGroup (circleGroup w a F) :=
  rational_pointGroup _ _ _ hF

private theorem norm_ratio {z : ℂ} (hz : z ≠ 0) : ‖z / star z‖ = 1 := by
  rw [norm_div, norm_star, div_self (norm_ne_zero_iff.mpr hz)]

private theorem exists_ratio {z : ℂ} (hz : ‖z‖ = 1) : ∃ u : ℂ, u ≠ 0 ∧ u / star u = z := by
  let t : Circle := ⟨z, mem_sphere_zero_iff_norm.mpr hz⟩
  obtain ⟨θ, hθ⟩ := Circle.exp_surjective t
  let u := Circle.exp (θ / 2)
  have he : u * u = t := by rw [show u = Circle.exp (θ / 2) from rfl, ← Circle.exp_add, add_halves, hθ]
  refine ⟨u, u.coe_ne_zero, ?_⟩
  rw [((norm_one_iff_star_inv _).mp u.norm_coe).2, div_inv_eq_mul]
  exact congrArg (fun x : Circle => (x : ℂ)) he

/-- The parameter of the original circle is `z / conj z`. -/
theorem circleOperator_eq (w : ℤ) (a : Fin r → ℤ) (F : Mat r) {z : ℂ} (hz : z ≠ 0) :
    torusOperator 0 (fun i => 2 * a i - w) F z = torusOperator w a F (z / star z) := by
  obtain ⟨hn, hs⟩ := (norm_one_iff_star_inv _).mp (norm_ratio hz)
  have he (p : ℤ) :
      z ^ (2 * p - w) * (star z) ^ (0 - (2 * p - w)) =
        (z / star z) ^ p * (star (z / star z)) ^ (w - p) := by
    rw [hs, inv_zpow, ← zpow_neg, ← zpow_add₀ hn, show p + -(w - p) = 2 * p - w by omega,
      zero_sub, zpow_neg, div_zpow, div_eq_mul_inv]
  simp only [torusOperator, he]

theorem circleOperator_mem (hF : F.det ≠ 0) {z : ℂ} (hz : ‖z‖ = 1) :
    torusOperator w a F z ∈ circleGroup w a F := by
  obtain ⟨u, hu, rfl⟩ := exists_ratio hz
  rw [← circleOperator_eq w a F hu]
  exact torus_le_pointGroup _ _ _ (torusOperator_mem _ _ _ hF hu)

/-- This is the smallest rational algebraic subgroup containing the
operators of the original unit circle. -/
theorem circleGroup_le_iff {G : Set (Mat r)} (hF : F.det ≠ 0) (hG : RationalGroup G) :
    circleGroup w a F ⊆ G ↔ ∀ z : ℂ, ‖z‖ = 1 → torusOperator w a F z ∈ G := by
  refine ⟨fun h z hz => h (circleOperator_mem hF hz), fun h => pointGroup_le _ _ _ hG ?_⟩
  rw [hodgeTorus_eq_range _ _ _ hF]
  rintro _ ⟨⟨z, hz⟩, rfl⟩
  change torusOperator 0 (fun i => 2 * a i - w) F z ∈ G
  rw [circleOperator_eq w a F hz]
  exact h _ (norm_ratio hz)

theorem circleGroup_le_pointGroup (hF : F.det ≠ 0) : circleGroup w a F ⊆ pointGroup w a F :=
  (circleGroup_le_iff hF (rational_pointGroup w a F hF)).mpr fun z hz =>
    torus_le_pointGroup _ _ _ (torusOperator_mem w a F hF ((norm_one_iff_star_inv z).mp hz).1)

theorem circleGroup_le_isometry (hF : Polarized w a Q F) : circleGroup w a F ⊆ formIsometries Q := by
  apply (circleGroup_le_iff hF.basis (rational_formIsometries Q)).mpr
  intro z hz
  obtain ⟨hn, hs⟩ := (norm_one_iff_star_inv z).mp hz
  refine ⟨torus_invertible w a F hF.basis (torusOperator_mem w a F hF.basis hn), ?_⟩
  rw [hF.torusOperator_pull hn, hs, ← mul_zpow, mul_inv_cancel₀ hn, _root_.one_zpow, one_smul]

theorem pointGroup_zero_eq_circleGroup (hF : F.det ≠ 0) : pointGroup 0 a F = circleGroup 0 a F := by
  refine Subset.antisymm (pointGroup_le _ _ _ (rational_circleGroup hF) ?_) (circleGroup_le_pointGroup hF)
  rw [hodgeTorus_eq_range _ _ _ hF]
  rintro _ ⟨⟨z, hz⟩, rfl⟩
  let u := z / (‖z‖ : ℂ)
  have hn := norm_ne_zero_iff.mpr hz
  have he : u * (‖z‖ : ℂ) = z := div_mul_cancel₀ _ (by exact_mod_cast hn)
  change torusOperator 0 a F z ∈ circleGroup 0 a F
  rw [← he, torusOperator_mul _ _ _ hF, torusOperator_real _ _ _ hF _ hn, zpow_zero, one_smul, mul_one]
  exact circleOperator_mem hF (by simp [u, hn])

/-- Both groups have the same adjoint image. -/
theorem action_circleGroup (hF : F.det ≠ 0) :
    EndHodge.action '' circleGroup w a F = EndHodge.action '' pointGroup w a F := by
  have hl : EndHodge.label (fun i => 2 * a i - w) = fun i => 2 * EndHodge.label a i - 0 := by
    funext i
    simp only [EndHodge.label]
    ring
  rw [circleGroup, EndHodge.image_pointGroup 0 _ hF, EndHodge.image_pointGroup w a hF, hl]
  exact (pointGroup_zero_eq_circleGroup (EndHodge.action_det_ne hF)).symm

/-- Each complex point of the full group is a scalar multiple of a
complex point of the circle group. In weight zero take scalar one. -/
theorem pointGroup_scalar_circle (hF : F.det ≠ 0) (hT : T ∈ pointGroup w a F) :
    ∃ c : ℂ, c ≠ 0 ∧ (w = 0 → c = 1) ∧ ∃ U ∈ circleGroup w a F, T = c • U := by
  by_cases hw : w = 0
  · subst w
    rw [pointGroup_zero_eq_circleGroup hF] at hT
    exact ⟨1, one_ne_zero, fun _ => rfl, T, hT, (one_smul _ _).symm⟩
  have hm : EndHodge.action T ∈ EndHodge.action '' circleGroup w a F := by
    rw [action_circleGroup hF]
    exact mem_image_of_mem _ hT
  obtain ⟨U, hu, he⟩ := hm
  let G := rational_circleGroup (w := w) (a := a) hF
  obtain ⟨V, hv, huv, hvu⟩ := G.inverse_mem U hu
  have hd : (T * V).det ≠ 0 := by
    rw [Matrix.det_mul]
    exact mul_ne_zero ((rational_pointGroup w a F hF).det_ne hT) (G.det_ne hv)
  have ha : EndHodge.action (T * V) = 1 := by
    rw [EndHodge.action_mul, ← he, ← EndHodge.action_mul, huv, EndHodge.action_one]
  obtain ⟨c, hc, ht⟩ := scalar_of_action_one hd ha
  refine ⟨c, hc, fun h => (hw h).elim, U, hu, ?_⟩
  calc
    T = (T * V) * U := by rw [mul_assoc, hvu, mul_one]
    _ = c • U := by rw [ht, Matrix.smul_mul, one_mul]

/-- The scalar condition gives an exact membership test at all weights. -/
theorem mem_pointGroup_iff_scalar_circle (hF : F.det ≠ 0) :
    T ∈ pointGroup w a F ↔
      ∃ c : ℂ, c ≠ 0 ∧ (w = 0 → c = 1) ∧ ∃ U ∈ circleGroup w a F, T = c • U := by
  refine ⟨pointGroup_scalar_circle hF, ?_⟩
  rintro ⟨c, hc, he, U, hu, rfl⟩
  have hm := circleGroup_le_pointGroup hF hu
  by_cases hw : w = 0
  · rwa [he hw, one_smul]
  simpa only [Matrix.smul_mul, one_mul] using
    (rational_pointGroup w a F hF).mul_mem _ (scalar_mem_pointGroup hw hF hc) _ hm

/-! ## The isometry subgroup and the orbit dimension -/

/-- For an isometry the scalar can contribute a sign.
Its square always belongs to the circle group. -/
theorem point_isometry_square_mem_circle (hF : Polarized w a Q F)
    (hT : T ∈ pointGroup w a F ∩ formIsometries Q) : T * T ∈ circleGroup w a F := by
  let G := rational_circleGroup (w := w) (a := a) hF.basis
  by_cases hr : r = 0
  · subst r
    rw [Subsingleton.elim (T * T) 1]
    exact G.one_mem
  have hn : Q.map (algebraMap ℚ ℂ) ≠ 0 := by
    intro he
    apply hF.form_unit.ne_zero
    rw [he, Matrix.det_zero (Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hr))]
  obtain ⟨c, _, _, U, hu, he⟩ := pointGroup_scalar_circle hF.basis hT.1
  have hi := (circleGroup_le_isometry hF hu).2
  have ht := hT.2.2
  rw [he, Matrix.transpose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hi] at ht
  have hc : c * c = 1 := smul_left_injective ℂ hn (ht.trans (one_smul ℂ _).symm)
  rw [he, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hc, one_smul]
  exact G.mul_mem U hu U hu

/-- The isometries of the full point group have the Lie algebra
of the circle group. -/
theorem lie_circle (hF : Polarized w a Q F) :
    lieSpace (rational_circleGroup (w := w) (a := a) hF.basis) =
      lieSpace ((rational_pointGroup w a F hF.basis).inter (rational_formIsometries Q)) := by
  let G := rational_circleGroup (w := w) (a := a) hF.basis
  let H := (rational_pointGroup w a F hF.basis).inter (rational_formIsometries Q)
  refine le_antisymm (lieSpace_mono G H (subset_inter (circleGroup_le_pointGroup hF.basis)
    (circleGroup_le_isometry hF))) ?_
  intro X hx
  have ht (t : ℝ) : expFlow X t ∈ circleGroup w a F := by
    rw [← add_halves t, expFlow_add]
    exact point_isometry_square_mem_circle hF (H.expFlow_mem hx _)
  have he := G.real_deriv_mem_lie (expFlow_zero X) (Filter.Eventually.of_forall ht) (expFlow_analytic X)
  rwa [show (fun i j => deriv (fun t => expFlow X t i j) 0) = X from
    Matrix.ext fun i j => (expFlow_deriv X i j).deriv] at he

/-- The two groups give the same orbit dimension on the marked filtration. -/
theorem rank_circle (hF : Polarized w a Q F) :
    Filtered.rank (parabolicSpace a F) (lieSpace (rational_circleGroup (w := w) (a := a) hF.basis)) =
      Filtered.rank (parabolicSpace a F) (lieSpace (rational_pointGroup w a F hF.basis)) := by
  let G := rational_pointGroup w a F hF.basis
  rw [lie_circle hF, RationalGroup.lieSpace_inter]
  exact (HodgeTensors.rank_inter_isometries hF (GradingLie.closed_lie G) (grade_mem_lie _ _ _ hF.basis)
    (lieSpace_mono G (rational_similitudeGroup Q) (pointGroup_le_similitudeGroup hF))).symm

end ZilberPink.Coordinates.HodgeClasses

/-!
## Removing scalars on the real identity component

Suppose the larger group consists of scalar multiples of isometries
in the smaller group. Divide by the positive square root of the
similitude multiplier. The normalized identity component is connected
and lies in the union of the smaller group and its negative. These
sets are closed in GL and are either equal or disjoint.
-/

namespace ZilberPink.Coordinates.HodgeClasses
open Matrix Set
noncomputable section
variable {r : ℕ} {G H : Set (Mat r)} {Q : Matrix (Fin r) (Fin r) ℚ}

private theorem mem_of_closure (hH : RationalGroup H) {T : Mat r}
    (hT : T ∈ closure H) (hd : T.det ≠ 0) : T ∈ H := by
  refine hH.mem_of_affine (fun p hp => ?_) hd
  have hc : Continuous (fun A : Mat r => MatrixWords.eval A p) :=
    p.continuous_eval.comp (continuous_pi fun _ => continuous_id.matrix_elem _ _)
  exact closure_minimal hp (isClosed_eq hc continuous_const) hT

private theorem subset_of_sign (hH : RationalGroup H) {K : Set (Mat r)}
    (hc : IsPreconnected K) (h₁ : 1 ∈ K) (hs : ∀ T ∈ K, T ∈ H ∨ -T ∈ H) : K ⊆ H := by
  intro T hT
  rcases hs T hT with ht | ht
  · exact ht
  have hcov : K ⊆ closure H ∪ (fun A => -A) ⁻¹' closure H :=
    fun A hA => (hs A hA).imp (fun h => subset_closure h) (fun h => subset_closure h)
  obtain ⟨A, hA, ha, hn⟩ := isPreconnected_closed_iff.mp hc _ _ isClosed_closure
    (isClosed_closure.preimage continuous_neg) hcov ⟨1, h₁, subset_closure hH.one_mem⟩
    ⟨T, hT, subset_closure ht⟩
  have hd : A.det ≠ 0 ↔ (-A).det ≠ 0 := by simp [det_neg]
  have hd' := (hs A hA).elim (fun h => hH.det_ne h) (fun h => hd.mpr (hH.det_ne h))
  obtain ⟨B, hb, he, _⟩ := hH.inverse_mem A (mem_of_closure hH ha hd')
  have hm := hH.mul_mem _ (mem_of_closure hH hn (hd.mp hd')) _ hb
  rw [neg_mul, he] at hm
  simpa using hH.mul_mem _ hm _ ht

variable (hG : RationalGroup G) (hH : RationalGroup H) (hQ : Q.det ≠ 0)
    (hi : H ⊆ formIsometries Q) (hs : ∀ X ∈ G, ∃ a : ℂ, a ≠ 0 ∧ ∃ S ∈ H, X = a • S)
include hG hH hQ hi hs

/-- Every element in the larger real identity component is a positive
multiple of an element in the smaller real identity component. -/
theorem realIdentityGroup_of_scalar {T : Mat r} (hT : T ∈ realIdentityGroup G) :
    ∃ a : ℝ, 0 < a ∧ ∃ S ∈ realIdentityGroup H, T = (a : ℂ) • S := by
  by_cases hr : r = 0
  · subst r
    exact ⟨1, zero_lt_one, 1, hH.one_mem_realIdentityGroup, Subsingleton.elim _ _⟩
  letI : NeZero r := ⟨hr⟩
  let N := Q.map (algebraMap ℚ ℂ)
  obtain ⟨i, j, hij⟩ : ∃ i j, N i j ≠ 0 := by
    by_contra! h
    have he : Q = 0 := Matrix.ext fun i j => by simpa [N] using h i j
    exact hQ (by rw [he, det_zero ⟨(0 : Fin r)⟩])
  have he (a : ℂ) (S : Mat r) (hm : S ∈ H) :
      (a • S).transpose * N * (a • S) = a ^ 2 • N := by
    rw [transpose_smul, smul_mul_assoc, mul_smul_comm, smul_mul_assoc, (hi hm).2, smul_smul, pow_two]
  have hg : G ⊆ similitudeGroup Q := by
    intro X hx
    obtain ⟨a, ha, S, hm, rfl⟩ := hs X hx
    exact ⟨hG.det_ne hx, _, pow_ne_zero _ ha, he a S hm⟩
  let q := fun X : Mat r => Real.sqrt (((X.transpose * N * X) i j / N i j).re)
  have hq : Continuous q := by unfold q; fun_prop
  have hp (X : Mat r) (hx : X ∈ realIdentityGroup G) :
      0 < q X ∧ X.transpose * N * X = (q X : ℂ) ^ 2 • N := by
    obtain ⟨c, hc, h⟩ := realIdentityGroup_similitude hg hx
    change X.transpose * N * X = (c : ℂ) • N at h
    have hm : q X = Real.sqrt c := by
      simp only [q, h, smul_apply, smul_eq_mul, mul_div_cancel_right₀ _ hij, Complex.ofReal_re]
    rw [hm, ← Complex.ofReal_pow, Real.sq_sqrt hc.le]
    exact ⟨Real.sqrt_pos.mpr hc, h⟩
  have hn (X : Mat r) (hx : X ∈ realIdentityGroup G) : (q X : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (hp X hx).1.ne'
  let f := fun X : Mat r => (q X : ℂ)⁻¹ • X
  have hf : ContinuousOn f (realIdentityGroup G) :=
    ((Complex.continuous_ofReal.comp hq).continuousOn.inv₀ hn).smul continuousOn_id
  let K := f '' realIdentityGroup G
  have hc : IsPreconnected K := hG.isPathConnected_realIdentityGroup.isConnected.isPreconnected.image f hf
  have h₁ : 1 ∈ K := ⟨1, hG.one_mem_realIdentityGroup, by simp [f, q, hij]⟩
  have hk : K ⊆ H := by
    apply subset_of_sign hH hc h₁
    rintro _ ⟨X, hx, rfl⟩
    obtain ⟨a, _, S, hm, ha⟩ := hs X (realIdentityGroup_subset hx)
    have hb : a ^ 2 • N = (q X : ℂ) ^ 2 • N := by rw [← he a S hm, ← ha, (hp X hx).2]
    have hs' : a ^ 2 = (q X : ℂ) ^ 2 := mul_right_cancel₀ hij (congrArg (fun A : Mat r => A i j) hb)
    have heq : f X = ((q X : ℂ)⁻¹ * a) • S := by
      rw [← smul_smul, ← ha]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs' with h | h
    · left
      simpa [heq, h, hn X hx] using hm
    right
    simpa [heq, h, hn X hx] using hm
  have hreal : K ⊆ realPoints H := by
    refine fun A ha => ⟨hk ha, ?_⟩
    obtain ⟨X, hx, rfl⟩ := ha
    ext k l
    have h := congrArg (fun A : Mat r => A k l) (JoinedIn.target_mem hx).2
    simp only [map_apply, f, smul_apply, smul_eq_mul, map_mul, map_inv₀, Complex.conj_ofReal] at h ⊢
    rw [h]
  have hh := hc.subset_connectedComponentIn h₁ hreal
  rw [hH.connectedComponentIn_realPoints] at hh
  exact ⟨q T, (hp T hT).1, f T, hh ⟨T, hT, rfl⟩, (smul_inv_smul₀ (hn T hT) T).symm⟩

theorem orbitFrames_eq_of_scalar (hle : H ⊆ G) (a : Fin r → ℤ) (F : Mat r) :
    orbitFrames a (realIdentityGroup G) F = orbitFrames a (realIdentityGroup H) F := by
  apply Subset.antisymm
  · rintro A ⟨hd, T, hT, he⟩
    obtain ⟨c, hc, S, hS, rfl⟩ := realIdentityGroup_of_scalar hG hH hQ hi hs hT
    refine ⟨hd, S, hS, fun p => ?_⟩
    rw [he p, smul_mul_assoc]
    ext v
    constructor
    · rintro ⟨u, hu, rfl⟩
      rw [smul_mulVec]
      exact (stepSpace a (S * F) p).smul_mem _ ⟨u, hu, rfl⟩
    rintro ⟨u, hu, rfl⟩
    refine ⟨(c : ℂ)⁻¹ • u, fun i h => by simp [hu i h], ?_⟩
    rw [smul_mulVec, mulVec_smul, smul_inv_smul₀ (Complex.ofReal_ne_zero.mpr hc.ne')]
  rintro A ⟨hd, T, hT, he⟩
  exact ⟨hd, T, JoinedIn.mono hT (fun _ h => ⟨hle h.1, h.2⟩), he⟩

theorem genericDomain_eq_of_scalar (hle : H ⊆ G) (w : ℤ) (a : Fin r → ℤ) (F : Mat r) :
    genericDomain w a Q G F = genericDomain w a Q H F := by
  unfold genericDomain
  rw [orbitFrames_eq_of_scalar hG hH hQ hi hs hle a F]

end
end ZilberPink.Coordinates.HodgeClasses

/-!
## Connected Hodge domains for the special Mumford–Tate group

For a fixed polarization and type, the full and special Mumford–Tate
groups give the same containment tests and connected flag orbits.
Passing to the quotient uses the same level on both sides.
-/

namespace ZilberPink.Coordinates.HodgeClasses
open Set
variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ} {F D : Mat r}

theorem circleGroup_subset_iff (hF : Polarized w a Q F) (hD : Polarized w a Q D) :
    circleGroup w a F ⊆ circleGroup w a D ↔ pointGroup w a F ⊆ pointGroup w a D := by
  constructor
  · intro h T hT
    obtain ⟨c, hc, hw, S, hs, he⟩ := pointGroup_scalar_circle hF.basis hT
    exact (mem_pointGroup_iff_scalar_circle hD.basis).mpr ⟨c, hc, hw, S, h hs, he⟩
  intro h
  have he : lieSpace (rational_circleGroup (w := w) (a := a) hF.basis) ≤
      lieSpace (rational_circleGroup (w := w) (a := a) hD.basis) := by
    rw [lie_circle hF, lie_circle hD]
    exact lieSpace_mono _ _ (inter_subset_inter h Subset.rfl)
  exact (rational_circleGroup hD.basis).pointGroup_subset_of_lie hF.basis he

theorem genericDomain_circle (hF : Polarized w a Q F) (E : Mat r) :
    genericDomain w a Q (pointGroup w a F) E = genericDomain w a Q (circleGroup w a F) E := by
  refine genericDomain_eq_of_scalar (rational_pointGroup w a F hF.basis) (rational_circleGroup hF.basis)
    hF.nondegenerate (circleGroup_le_isometry hF) ?_ (circleGroup_le_pointGroup hF.basis) w a E
  intro T hT
  obtain ⟨c, hc, _, S, hs, he⟩ := pointGroup_scalar_circle hF.basis hT
  exact ⟨c, hc, S, hs, he⟩

variable {B : ModelObj} (V : Variation B.M r) {z x : B.X} {Γ : Subgroup (RationalChange r)}

theorem periodSubdomain_circle (hg : V.monodromyGroup z ≤ Γ) (hF : Polarized V.weight V.label (V.Q z) F) :
    V.periodSubdomain hg (pointGroup V.weight V.label F) F =
      V.periodSubdomain hg (circleGroup V.weight V.label F) F := by
  unfold Variation.periodSubdomain
  rw [genericDomain_circle hF F]

variable (hx : V.GenericByPaths (whole B.X) x) (γ : Path (B.M.point x) (B.M.point z))
include hx

theorem genericGroup_at_generic :
    V.genericGroup z = pointGroup V.weight V.label (V.transportedFrame γ).val :=
  (V.genericGroup_eq_transport B.smooth ((V.genericByPaths_iff_smooth B.smooth).mp hx).2 γ).trans
    (V.pointGroup_transportedFrame γ).symm

theorem hodgeDomain_circle :
    V.hodgeDomain z = genericDomain V.weight V.label (V.Q z)
      (circleGroup V.weight V.label (V.transportedFrame γ).val) (V.transportedFrame γ).val :=
  (V.hodgeDomain_eq_of_max B.smooth ((V.genericByPaths_iff_smooth B.smooth).mp hx).2 γ).trans
    (genericDomain_circle (V.polarized_transportedFrame γ) _)

end ZilberPink.Coordinates.HodgeClasses
