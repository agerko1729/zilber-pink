import ZilberPink.ABRInterior
import ZilberPink.DetectorLength
import ZilberPink.GradingProjectorCert
import ZilberPink.PointBounds.TensorTests
import ZilberPink.RationalAdvanceColumn
import ZilberPink.RationalAdvanceMax

/-!
# The Lie projector of a group detected by one short line

The rational covector is a multiple of the polarization paired
against the integral detector. The scalar test for the detector
then intertwines the two Weil operators. Its polarized adjoint
forms an integral clearing problem with a short orthonormal model.
The group may be larger than the point group.
-/

namespace ZilberPink.Coordinates.Intrinsic

open Matrix Tensor EndHodge GradingProjector
open scoped ComplexOrder
noncomputable section

variable {r m k : ℕ} {Q : Matrix (Fin r) (Fin r) ℚ} {B : Mat r} {a : Fin r → ℤ} {w : ℤ}
local notation "q" => Q.map (algebraMap ℚ ℂ)
local notation "W" => torusOperator w a B Complex.I

theorem line_kernel {G : Set (Mat r)} (hG : RationalGroup G) (D : LineDetector G)
    (z : Word r D.m D.k → ℂ) (hz : z ⬝ᵥ D.v ≠ 0) (x : Vec (r*r)) :
    (probe z D.v D.v).mulVec x = 0 ↔ unpack x ∈ lieSpace hG := by
  rw [probe_apply,sub_eq_zero,D.mem_lieSpace_iff]
  let u := (infinitesimal D.m D.k x).mulVec D.v
  constructor
  · intro h
    have he : u = ((z ⬝ᵥ D.v)⁻¹ * (z ⬝ᵥ u)) • D.v := by
      rw [mul_smul,←h,inv_smul_smul₀ hz]
    refine ⟨(z ⬝ᵥ D.v)⁻¹ * (z ⬝ᵥ u),fun i => ?_⟩
    have hd := flow x D.v i
    change HasDerivAt _ (u i) 0 at hd
    rwa [he] at hd
  rintro ⟨c,hc⟩
  have he : u = c • D.v := funext fun i => (flow x D.v i).unique (hc i)
  change _ • u = (z ⬝ᵥ u) • D.v
  rw [he,dotProduct_smul,smul_eq_mul,smul_smul,mul_comm]

set_option maxHeartbeats 900000 in
theorem line_tests_containing (hB : Polarized w a Q B) {M : Set (Mat r)}
    (hM : RationalGroup M) (hT : hodgeTorus w a B ⊆ M) (D : LineDetector M)
    {c : ℂ} (hc : c ≠ 0) (hR : FixedSpan.Integral (c • rho D.m D.k q))
    {T : Mat r} (ht : IsUnit T.det) (he : Tᴴ*T = (q).transpose*W)
    {H : ℕ} (hh : (Tensor.pair D.m D.k Q D.v D.v).re ≤ (H:ℝ)^2) :
    let ρ := rho (r := r) D.m D.k
    let u := (ρ T).mulVec D.v
    let F := probe (c • (ρ q).transpose.mulVec D.v) D.v D.v
    let G := probe (c • star u) u u
    (∀ i, ‖u i‖ ≤ H) ∧ FixedSpan.Integral F ∧
    F * action W = ρ W * F ∧ G * action T = ρ T * F ∧
    ∀ x, F.mulVec x = 0 ↔ x ∈ subspace (lieSpace hM) := by
  let ρ := rho (r := r) D.m D.k
  let u := (ρ T).mulVec D.v
  let z := (ρ q).transpose.mulVec D.v
  obtain ⟨p,hp⟩ := D.exists_homogeneousWeight hB.basis hT
  have hv : D.v ∈ hodgeVectors w a B D.m D.k p := ⟨D.integral,D.balanced_of_torus hB hT,hp⟩
  obtain ⟨he',hs⟩ := tensor_frame hB hv he
  have hf : (ρ W).mulVec D.v = D.v := hv.2.1.weil_fixed hB.basis
  have hw : IsUnit (W).det := isUnit_iff_ne_zero.mpr (torus_invertible w a B hB.basis
    (torusOperator_mem w a B hB.basis Complex.I_ne_zero))
  have hz : (c • z) ⬝ᵥ D.v ≠ 0 := by
    rw [smul_dotProduct,smul_eq_mul]
    apply mul_ne_zero hc
    rw [dotProduct_comm,show z = (rho D.m D.k q).transpose.mulVec D.v from rfl,dotProduct_transpose_mulVec]
    have h := pair_pos_of_fixed D.m D.k (weil_posDef hB) D.ne hf
    rw [D.integral.real] at h
    exact h.ne'
  refine ⟨fun i => ?_,integral_probe (integral_covector hR D.integral) D.integral D.integral,?_,?_,
    fun x => line_kernel hM D _ hz x⟩
  · rw [hs] at hh
    exact (sq_le_sq₀ (norm_nonneg _) (Nat.cast_nonneg _)).mp
      ((Finset.single_le_sum (f:=fun j => ‖u j‖^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)).trans hh)
  · have h := probe_change (c • z) (c • z) D.v D.v W hw
      (by rw [mulVec_smul,show z = (rho D.m D.k q).transpose.mulVec D.v from rfl,covector_fixed hB hv])
    rwa [hf] at h
  exact probe_change (c • z) (c • star u) D.v D.v T ht (by rw [mulVec_smul,he'])

theorem line_tests (hB : Polarized w a Q B) (D : LineDetector (pointGroup w a B))
    {c : ℂ} (hc : c ≠ 0) (hR : FixedSpan.Integral (c • rho D.m D.k q))
    {T : Mat r} (ht : IsUnit T.det) (he : Tᴴ*T = (q).transpose*W)
    {H : ℕ} (hh : (Tensor.pair D.m D.k Q D.v D.v).re ≤ (H:ℝ)^2) :
    let ρ := rho (r := r) D.m D.k
    let u := (ρ T).mulVec D.v
    let F := probe (c • (ρ q).transpose.mulVec D.v) D.v D.v
    let G := probe (c • star u) u u
    (∀ i, ‖u i‖ ≤ H) ∧ FixedSpan.Integral F ∧
    F * action W = ρ W * F ∧ G * action T = ρ T * F ∧
    ∀ x, F.mulVec x = 0 ↔ x ∈ subspace (lieSpace (rational_pointGroup w a B hB.basis)) :=
  line_tests_containing hB (rational_pointGroup _ _ _ hB.basis) (torus_le_pointGroup _ _ _) D hc hR ht he hh

private theorem self_adjoint {U : Submodule ℂ (Vec r)} (P : Projector Q U) :
    q * P.val = P.valᴴ * q := by
  have h : P.valᴴ = P.val.transpose := by
    ext i j
    obtain ⟨t,ht⟩ := rational_of_fixed (fun σ => congrFun (congrFun (P.rational σ) j) i)
    simp [conjTranspose_apply,←ht]
  rw [h]
  exact P.adj

/-- The constant is fixed before selecting the Hodge frame. -/
theorem line_denominator_containing (Q : Matrix (Fin r) (Fin r) ℚ) (m k : ℕ) :
    ∃ C : ℕ, ∀ {w a B} (_hB : Polarized w a Q B) {M : Set (Mat r)}
      (hM : RationalGroup M) (_hT : hodgeTorus w a B ⊆ M) (D : LineDetector M),
      D.m = m → D.k = k → ∀ H : ℕ, 1 ≤ H →
      (Tensor.pair D.m D.k Q D.v D.v).re ≤ (H:ℝ)^2 →
      ∀ P : Projector (form Q) (subspace (lieSpace hM)),
      ∃ d : ℤ, d ≠ 0 ∧ FixedSpan.Integral ((d:ℂ) • P.val) ∧ d.natAbs ≤ C*H^(9*(r*r)) := by
  by_cases hn : Q.det = 0
  · exact ⟨0,fun {_ _ _} hB => (hB.nondegenerate hn).elim⟩
  let S := (form Q).map (algebraMap ℚ ℂ)
  let J := Word r m k
  let R := rho m k (Q.map (algebraMap ℚ ℂ))
  obtain ⟨b,hb,hS⟩ := FixedSpan.clear (v := S⁻¹) (by
    unfold S
    rw [←EndHodge.map_inv _ (form_det_ne hn)]
    exact fun i j => ⟨_,rfl⟩)
  obtain ⟨c,hc,hR⟩ := clear_rho m k Q
  obtain ⟨C,hC⟩ := polarized_denominator (r*r)
  obtain ⟨L,hL⟩ := probe_bound r m k c
  obtain ⟨N,hN⟩ := exists_nat_ge ‖b*c‖
  let K := max L N
  refine ⟨C*(1+Fintype.card J*K^3)^(r*r),?_⟩
  intro w a B hB M hM htM D hm hk H hH hh P
  subst m k
  obtain ⟨T,ht,he,he',he''⟩ := frame hB
  let W₀ := torusOperator w a B Complex.I
  let ρ := rho (r := r) D.m D.k
  let u := (ρ T).mulVec D.v
  let F : Unit → Matrix J (Fin (r*r)) ℂ := fun _ => probe (c • R.transpose.mulVec D.v) D.v D.v
  let G : Unit → Matrix J (Fin (r*r)) ℂ := fun _ => probe (c • star u) u u
  obtain ⟨hu,hi,hf,hg,hker⟩ := line_tests_containing hB hM htM D hc hR ht he hh
  have hT : IsUnit (ρ T).det := (isUnit_iff_isUnit_det _).mp
    (rho_isUnit _ _ ((isUnit_iff_isUnit_det _).mpr ht))
  have hU : IsUnit (action T).det := isUnit_iff_ne_zero.mpr (action_det_ne ht.ne_zero)
  have h₁ : (ρ T)ᴴ * ρ T = (ρ W₀)ᴴ * R := by
    unfold ρ R W₀
    rw [←rho_conjTranspose,←rho_mul,he',rho_mul,rho_conjTranspose]
  have hfp (i : Unit) : F i*P.val = 0 := by
    refine Matrix.ext_iff_mulVec.mpr fun x => ?_
    rw [←mulVec_mulVec,zero_mulVec]
    exact (hker _).mpr (P.lands _)
  obtain ⟨A,hA⟩ := integral_gram hR hS (F := F) (fun _ => hi)
  have h₂ : ‖b*c‖ ≤ (K*H^3 : ℕ) := hN.trans (Nat.cast_le.mpr
    ((le_max_right L N).trans (le_mul_of_one_le_right' (one_le_pow₀ hH))))
  have h₃ i j t : ‖G i j t‖ ≤ (K*H^3 : ℕ) :=
    (hL u u H hu hu j t).trans (Nat.cast_le.mpr (Nat.mul_le_mul_right _ (le_max_left L N)))
  obtain ⟨d,hd,hd',Z,hZ⟩ := hC S (action W₀) (action T) P.val R (ρ W₀) (ρ T) F G
    (EndHodge.polarized hB).form_unit hU hT he'' h₁ (fun _ => hf) (fun _ => hg)
    (self_adjoint P) hfp (fun x hx => P.fixes x ((hker _).mp (hx ())))
    (b*c) A (mul_ne_zero hb hc) hA _ h₂ h₃
  refine ⟨d,hd,fun i j => ⟨Z i j,congrFun (congrFun hZ i) j⟩,hd'.trans ?_⟩
  rw [Fintype.card_unit,one_mul,mul_assoc,pow_mul H 9,←mul_pow]
  refine Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ _)
  calc
    _ ≤ H^9 + Fintype.card J * (K*H^3)^3 := Nat.add_le_add_right (one_le_pow₀ hH) _
    _ = _ := by ring

theorem line_denominator (Q : Matrix (Fin r) (Fin r) ℚ) (m k : ℕ) :
    ∃ C : ℕ, ∀ {w a B} (hB : Polarized w a Q B) (D : LineDetector (pointGroup w a B)),
      D.m = m → D.k = k → ∀ H : ℕ, 1 ≤ H →
      (Tensor.pair D.m D.k Q D.v D.v).re ≤ (H:ℝ)^2 →
      ∀ P : Projector (form Q) (subspace (lieSpace (rational_pointGroup w a B hB.basis))),
      ∃ d : ℤ, d ≠ 0 ∧ FixedSpan.Integral ((d:ℂ) • P.val) ∧ d.natAbs ≤ C*H^(9*(r*r)) := by
  obtain ⟨C, h⟩ := line_denominator_containing Q m k
  exact ⟨C, fun {w a B} hB => h hB (rational_pointGroup w a B hB.basis) (torus_le_pointGroup w a B)⟩

end
end ZilberPink.Coordinates.Intrinsic

/-!
# Intrinsic height controls the native Lie projector

Only the format and the polarization determine the constants.
An integral path brings a maximal fiber to the marking of a
fixed reference point without changing lengths or denominators.
-/

namespace ZilberPink.Coordinates.RationalAdvance

open Matrix Tensor GradingProjector EndHodge
noncomputable section

variable {r : ℕ}

theorem denominator_of_length (w : ℤ) (a : Fin r → ℤ) (Q : Matrix (Fin r) (Fin r) ℚ) :
    ∃ C : ℕ, ∀ {B} (hB : Polarized w a Q B) {H}, LengthBound w a Q B H →
      ∀ P : Projector (form Q) (subspace (lieSpace (rational_pointGroup w a B hB.basis))),
      ∃ d : ℤ, d ≠ 0 ∧ FixedSpan.Integral ((d:ℂ) • P.val) ∧ d.natAbs ≤ C*H^(9*(r*r)) := by
  let t := basisFormats r (MatrixWords.characterDegree w a)
  let N := 9*(r*r)
  choose C hC using fun j => Intrinsic.line_denominator Q t.1 (j+(j+j))
  let b := fun j => Fintype.card (Word r t.1 j) + 1
  let c := fun j => C j*(b j)^N
  refine ⟨(Finset.range (t.2+1)).sup c,?_⟩
  intro B hB H hH P
  obtain ⟨D,hm,hk⟩ := exists_detector_in_basisFormats (w := w) (a := a) hB.basis
  obtain ⟨d,hm',hk',hd⟩ := D.of_pairBound hB (H := H) (fun p => by rw [hm];exact hH.2 D.k hk p)
  have hb : 1 ≤ b D.k := Nat.le_add_left 1 _
  have hh : 1 ≤ b D.k * H := one_le_mul hb ((by decide : 1 ≤ 2).trans hH.1)
  have hh' : (Tensor.pair d.m d.k Q d.v d.v).re ≤ ((b D.k*H : ℕ):ℝ)^2 := by
    apply hd.trans
    rw [hm,Nat.cast_mul,mul_pow]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    have hle : Fintype.card (Word r t.1 D.k) ≤ (b D.k)^2 :=
      (Nat.le_succ _).trans (le_self_pow₀ hb (by decide))
    exact_mod_cast hle
  obtain ⟨n,hn,hi,hl⟩ := hC D.k hB d (hm'.trans hm) hk' _ hh hh' P
  rw [mul_pow,←mul_assoc] at hl
  exact ⟨n,hn,hi,hl.trans (Nat.mul_le_mul_right _ (Finset.le_sup (f := c)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))))⟩

variable {B : ModelObj} (V : Variation B.M r)

/-- No bound on the period matrix or arithmetic model is needed, even
when the marked point tends to the boundary. -/
theorem lieDenominator_le_intrinsicHeight :
    ∃ C : ℕ, ∀ Y : Subvariety B.X,
      lieDenominator V Y ≤ C * V.intrinsicHeight Y ^ (9 * (r*r)) := by
  letI := B.M.pathConnected_points
  let x : B.X := Classical.choice inferInstance
  obtain ⟨C,hC⟩ := denominator_of_length V.weight V.label (V.Q x)
  refine ⟨C,fun Y => ?_⟩
  obtain ⟨z,hz,hm,P,_⟩ := lieDenominator_spec V Y
  let γ := PathConnectedSpace.somePath (B.M.point z) (B.M.point x)
  have h := (V.intrinsicBound_transport_iff B.smooth hz hm
    (V.transportChange γ) (V.transportChange_integral γ) (V.transportChange_isometry γ) _).mp
      (V.intrinsicHeight_spec Y)
  obtain ⟨P',hp⟩ := transport_projector V γ P
  obtain ⟨d,hd,hi,hl⟩ := hC (V.polarized_transportedFrame γ) h P'
  exact (lieDenominator_le V ⟨z,hz,hm,P,d,hd,(hp d).mpr hi,rfl⟩).trans hl

end
end ZilberPink.Coordinates.RationalAdvance

/-!
# Integral columns at the generic rank in a fixed local marking

At a point of a subvariety the Lie space at a nearby generic
point contains the point grading. In the same marking the
polarization bounds the cleared projector by a constant times
its denominator, uniformly over all subvarieties.
-/

namespace ZilberPink.Coordinates.RationalAdvance

open Matrix Set GradingProjector EndHodge
noncomputable section
variable {B : ModelObj} {r : ℕ} (V : Variation B.M r) {i y : B.X} {Y : Subvariety B.X}

theorem chart_certificate (hi : y ∈ V.patch i) (hy : y ∈ (Y : Set B.X)) :
    ∃ (R : Submodule ℂ (Mat r)) (P : Projector (form (V.Q i)) (subspace R)),
      V.chartLieSpace hi ≤ R ∧ RationalSpace R ∧ GradingLie.Closed R ∧ grade V.weight V.label (V.H i y) ∈ R ∧
      Filtered.rank (parabolicSpace V.label (V.H i y)) R = V.data.a Y ∧
      ∃ d : ℤ, d ≠ 0 ∧ FixedSpan.Integral ((d:ℂ) • P.val) ∧ d.natAbs = lieDenominator V Y := by
  obtain ⟨z,hz,hiz,_,hsub,hm,_,hr⟩ :=
    V.exists_max_group_near_smooth B.smooth hy hi (V.openPatch i y hi)
  have hB := V.polarized z z (V.covers z)
  let hG := V.markedGroup_rational (V.covers z)
  obtain ⟨P,_⟩ := exists_projector_lie hB (GradingLie.rational_lie hG) (GradingLie.closed_lie hG)
    (grade_mem_lie _ _ _ hB.basis)
  obtain ⟨d,hd,hd',he⟩ := (least_at_max V hz hm P).1
  let e := V.transition hiz (V.covers z)
  let hK := V.markedGroup_rational hiz
  have hf : e.act '' V.markedGroup z z = V.markedGroup i z :=
    e.pointGroup_eq (V.compatibility _ _ _ hiz (V.covers z))
  have hl : e.act '' (lieSpace hG : Set (Mat r)) = (lieSpace hK : Set (Mat r)) := by
    have h : MapsTo e.reverse.act (V.markedGroup i z) (V.markedGroup z z) := by
      rw [←hf]
      rintro _ ⟨T,hT,rfl⟩
      rwa [e.reverse_act]
    refine subset_antisymm (image_subset_iff.mpr (e.maps_lie (image_subset_iff.mp hf.le))) ?_
    exact fun T hT => ⟨_,e.reverse.maps_lie h hT,e.act_reverse T⟩
  obtain ⟨P',_,hc⟩ := P.exists_marked (V.transition_integral hiz (V.covers z))
    hB.nondegenerate (V.polarized i y hi).nondegenerate (V.isometry _ _ _ hiz (V.covers z)) hl
  have hs := lieSpace_mono (V.markedGroup_rational hi) hK hsub
  refine ⟨_,P',hs,GradingLie.rational_lie hK,GradingLie.closed_lie hK,?_,hr,d,hd,hc d hd',he⟩
  exact hs (grade_mem_lie _ _ _ (V.polarized i y hi).basis)

theorem near_integer_columns (x : B.X) :
    ∃ C : ℕ, B.M.Near x (fun y => ∀ Y : Subvariety B.X, y ∈ (Y : Set B.X) →
      ∃ Z : Fin (r*r) → Matrix (Fin r) (Fin r) ℤ,
        let R := Submodule.span ℂ (range (fun j => (Z j).map (Int.castRingHom ℂ)))
        (∀ i j k, ‖(Z i j k : ℂ)‖ ≤ (C*lieDenominator V Y:ℕ)) ∧
        GradingLie.Closed R ∧ grade V.weight V.label (V.H x y) ∈ R ∧
        Filtered.rank (parabolicSpace V.label (V.H x y)) R = V.data.a Y ∧
        ∀ hi : y ∈ V.patch x, V.chartLieSpace hi ≤ R) := by
  obtain ⟨c,hc⟩ := column_bound V.weight V.label (V.Q x)
  let T := V.endomorphisms.endomorphisms
  obtain ⟨u,hu,h⟩ := T.near_weil_bound B.smooth (T.covers x)
  obtain ⟨U,hU⟩ := exists_nat_ge u
  have h₁ : 1 ≤ U := by exact_mod_cast hu.trans hU
  refine ⟨c*U,((V.openPatch x x (V.covers x)).and h).mono ?_⟩
  rintro y ⟨hy,hb⟩ Y hY
  obtain ⟨R,P,hs,hr,hl,hg,ha,d,hd,hi,he⟩ := chart_certificate V hy hY
  obtain ⟨Z,hZ,hZ'⟩ := hc _ U (V.polarized _ _ hy) h₁ (fun j => (hb j).trans hU)
    R P hr hl hg d hd hi
  refine ⟨Z,?_⟩
  dsimp only
  rw [hZ,←he]
  exact ⟨hZ',hl,hg,ha,fun _ => hs⟩

end
end ZilberPink.Coordinates.RationalAdvance
