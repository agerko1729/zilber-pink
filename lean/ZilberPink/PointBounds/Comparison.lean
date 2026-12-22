import ZilberPink.PointBounds.Character
import ZilberPink.PointBounds.InvariantTests
import ZilberPink.PointBounds.Spanning
import ZilberPink.RationalAdvancePath

/-!
# Polynomial clearing of Hodge tensor projectors

The constants are uniform in the polarized frame and the total
weight. The bound only uses a clearing integer for the native
point Lie projector.
-/

namespace ZilberPink.Coordinates.Intrinsic

open Matrix Tensor EndHodge GradingProjector
open scoped Kronecker
noncomputable section
variable {r m k : ℕ}
local notation "W" => Word r m k
local notation "E" => Fin (r*r)

private theorem test_bound (r m k : ℕ) :
    ∃ C : ℕ, ∀ (u : Word r m k → ℂ) (A : Mat (r*r)) (d : ℕ), (∀ i, ‖u i‖ ≤ 1) →
      (∀ i j, ‖A i j‖ ≤ d) → ∀ i j, ‖vectorTest (star u) u A i j‖ ≤ (C*d:ℕ) := by
  obtain ⟨C,hC⟩ := probe_bound r m k 1
  refine ⟨r*r*C,fun u A d hu ha ⟨s,i⟩ j => ?_⟩
  let v : Word r m k → ℂ := Pi.single j 1
  have hv (i) : ‖v i‖ ≤ (1:ℕ) := by
    simp only [v,Pi.single_apply,Nat.cast_one]
    split <;> simp
  have h := hC u v 1 (by simpa using hu) hv
  simp only [one_smul,one_pow,mul_one] at h
  have he := test_apply (star u) u v A s i
  rw [show v = Pi.single j 1 from rfl,mulVec_single_one] at he
  change vectorTest (star u) u A (s,i) j = (probe (star u) u v * A) i s at he
  rw [he,Matrix.mul_apply]
  calc
    _ ≤ ∑ _ : Fin (r*r), (C:ℝ)*d := norm_sum_le_of_le _ fun t _ => by
      rw [norm_mul]
      exact mul_le_mul (h i t) (ha t s) (norm_nonneg _) (Nat.cast_nonneg _)
    _ = _ := by simp [mul_assoc]

private theorem clear_twist (Q : Matrix (Fin r) (Fin r) ℚ) (m k : ℕ) (hq : Q.det ≠ 0) :
    let S := rho m k (Q.map (algebraMap ℚ ℂ))
    let R := ((form Q).map (algebraMap ℚ ℂ))⁻¹.transpose ⊗ₖ S
    ∃ a b : ℂ, a ≠ 0 ∧ b ≠ 0 ∧ FixedSpan.Integral (a • S⁻¹) ∧ FixedSpan.Integral (b • R) := by
  let q := Q.map (algebraMap ℚ ℂ)
  have he : (rho m k q)⁻¹ = rho m k (Q⁻¹.map (algebraMap ℚ ℂ)) := by
    apply inv_eq_right_inv
    rw [←rho_mul,show q = Q.map (algebraMap ℚ ℂ) from rfl,←Matrix.map_mul,
      mul_nonsing_inv Q (isUnit_iff_ne_zero.mpr hq)]
    simp
  obtain ⟨a,ha,ha'⟩ := clear_rho m k Q⁻¹
  obtain ⟨b,hb,hb'⟩ := clear_rho m k Q
  obtain ⟨c,hc,hc'⟩ := FixedSpan.clear (v:=((form Q).map (algebraMap ℚ ℂ))⁻¹) (by
    rw [←EndHodge.map_inv _ (form_det_ne hq)]
    exact fun i j => ⟨_,rfl⟩)
  rw [←he] at ha'
  refine ⟨a,c*b,ha,mul_ne_zero hc hb,ha',fun ⟨s,i⟩ ⟨t,j⟩ => ?_⟩
  obtain ⟨x,hx⟩ := hc' t s
  obtain ⟨y,hy⟩ := hb' i j
  refine ⟨x*y,?_⟩
  rw [Int.cast_mul,hx,hy]
  exact mul_mul_mul_comm _ _ _ _

/-- A polynomial in the native Lie denominator clears the polarized
projector onto the complex span of all integral Hodge tensors of
weight `p`. The test takes values in the tensor representation
tensored with the dual of the endomorphism space. Its coefficients in
orthonormal coordinates are bounded independently of the frame after
dividing by `d`. -/
theorem tensor_projector (Q : Matrix (Fin r) (Fin r) ℚ) (m k : ℕ) :
    ∃ C : ℕ, ∀ {w a B} (hB : Polarized w a Q B) (p : ℤ)
      (P : Projector (form Q) (subspace (lieSpace (rational_pointGroup w a B hB.basis))))
      (d : ℤ), d ≠ 0 → FixedSpan.Integral ((d:ℂ) • P.val) →
      let S := rho m k (Q.map (algebraMap ℚ ℂ))
      let H := Submodule.span ℂ (hodgeVectors w a B m k p)
      ∃ (K : Matrix (Word r m k) (Word r m k) ℂ) (b : ℤ),
        S*K = Kᴴ*S ∧ (∀ x, K.mulVec x ∈ H) ∧ (∀ x ∈ H, K.mulVec x = x) ∧
        b ≠ 0 ∧ b.natAbs ≤ C*d.natAbs^(3*Fintype.card (Word r m k)) ∧
        FixedSpan.Integral ((b:ℂ) • K) := by
  by_cases hq : Q.det = 0
  · exact ⟨0,fun {_ _ _} hB => (hB.nondegenerate hq).elim⟩
  let J := Word r m k
  let I := Fin (r*r) × J
  let ρ := rho (r:=r) m k
  let S := ρ (Q.map (algebraMap ℚ ℂ))
  let S' := (form Q).map (algebraMap ℚ ℂ)
  let R := S'⁻¹.transpose ⊗ₖ S
  obtain ⟨u,v,hu,hv,hu',hv'⟩ := clear_twist Q m k hq
  obtain ⟨C,hC⟩ := test_denominator (I:=I) J
  obtain ⟨M,hM⟩ := test_bound r m k
  obtain ⟨L,hL⟩ := exists_nat_ge ‖u*v‖
  let N := max M L
  let c := C*(1+Fintype.card I*N^3)^(Fintype.card J)
  refine ⟨max 1 c,?_⟩
  intro w a B hB p P d hd hi
  have hd' : (d:ℂ) ≠ 0 := by exact_mod_cast hd
  have hd'' : 1 ≤ d.natAbs := Int.natAbs_pos.mpr hd
  let H := Submodule.span ℂ (hodgeVectors w a B m k p)
  by_cases hn : ∃ y ∈ hodgeVectors w a B m k p, y ≠ 0
  swap
  · push Not at hn
    have h : H ≤ ⊥ := Submodule.span_le.mpr hn
    refine ⟨0,1,by simp,by simp,fun x hx => ?_,one_ne_zero,?_,?_⟩
    · rw [zero_mulVec]
      exact (show x = 0 from h hx).symm
    · exact one_le_mul (le_max_left _ _) (one_le_pow₀ hd'')
    · exact fun _ _ => ⟨0,by simp⟩
  obtain ⟨y,hy,hy'⟩ := hn
  obtain ⟨T,ht,he,he',he''⟩ := frame hB
  let W₀ := torusOperator w a B Complex.I
  let D := ρ W₀
  let U := ρ T
  let D' := action W₀
  let U' := action T
  have hw : IsUnit W₀.det := isUnit_iff_ne_zero.mpr (torus_invertible w a B hB.basis
    (torusOperator_mem w a B hB.basis Complex.I_ne_zero))
  have hS : IsUnit S.det := (isUnit_iff_isUnit_det _).mp
    (rho_isUnit _ _ ((isUnit_iff_isUnit_det _).mpr hB.form_unit))
  have hU : IsUnit U.det := (isUnit_iff_isUnit_det _).mp
    (rho_isUnit _ _ ((isUnit_iff_isUnit_det _).mpr ht))
  have hU' : IsUnit U'.det := isUnit_iff_ne_zero.mpr (action_det_ne ht.ne_zero)
  have h₁ : Uᴴ*U = Dᴴ*S := by
    unfold U D S ρ W₀
    rw [←rho_conjTranspose,←rho_mul,he',rho_mul,rho_conjTranspose]
  let V := U'⁻¹.transpose ⊗ₖ U
  let E₀ := D'⁻¹.transpose ⊗ₖ D
  have hV : IsUnit V.det := kronecker_unit _ _ (dual_unit _ hU') hU
  have h₂ : Vᴴ*V = E₀ᴴ*R := by
    simp only [V,E₀,R,conjTranspose_kronecker,←mul_kronecker_mul,h₁,dual_metric S' D' U' he'']
  obtain ⟨hpd,hpu⟩ := lie_normal hB P ht he''
  obtain ⟨l,z,hz,hzd,hzu,hyu⟩ := vector_normal hB hy hy' ht he
  let t := U.mulVec (l • y)
  let A := (d:ℂ) • P.val
  let A' := (d:ℂ) • (U'*P.val*U'⁻¹)
  let F := vectorTest z (l • y) A
  let G := vectorTest (star t) t A'
  have hA : A*D' = D'*A := by
    simp only [A,Matrix.smul_mul,Matrix.mul_smul]
    exact congrArg ((d:ℂ) • ·) hpd
  have hA' : A'*U' = U'*A := by
    simp only [A,A',Matrix.smul_mul,Matrix.mul_smul,nonsing_inv_mul_cancel_right _ _ hU']
  have hf : F*D = E₀*F := by
    have h := test_change z z (l • y) A A W₀ hw hzd hA
    rw [mulVec_smul,hy.2.1.weil_fixed hB.basis] at h
    exact h
  have hg : G*U = V*F := test_change z (star t) (l • y) A A' T ht hzu hA'
  obtain ⟨hF,hker⟩ := vector_kernel hB P hd' hi hy hy' z l hz
  have hH : H = F.mulVecLin.ker := integral_kernel_span hF hker
  obtain ⟨K,hk,hkl,hkf⟩ := metric_projection H S U hU (tensor_metric hB he he')
  have hfk : F*K = 0 := by
    refine Matrix.ext_iff_mulVec.mpr fun x => ?_
    rw [←mulVec_mulVec,zero_mulVec]
    exact hH.le (hkl x)
  have hu₀ : ‖u*v‖ ≤ (N*d.natAbs:ℕ) := hL.trans (Nat.cast_le.mpr
    ((le_max_right M L).trans (le_mul_of_one_le_right' hd'')))
  have hb (i j) : ‖A' i j‖ ≤ d.natAbs := by
    rw [show A' = (d:ℂ) • (U'*P.val*U'⁻¹) from rfl,Matrix.smul_apply,smul_eq_mul,norm_mul,
      Complex.norm_intCast,←Int.cast_abs,←Nat.cast_natAbs]
    exact mul_le_of_le_one_right (Nat.cast_nonneg _) (hpu i j)
  have hG (i j) : ‖G i j‖ ≤ (N*d.natAbs:ℕ) :=
    (hM t A' d.natAbs hyu hb i j).trans (Nat.cast_le.mpr (Nat.mul_le_mul_right _ (le_max_left _ _)))
  obtain ⟨b,hb₀,hb₁,hb₂⟩ := hC S D U K R E₀ V F G hS hU hV h₁ h₂ hf hg hk hfk
    (fun x hx => hkf x (hH.ge hx)) u v hu hv hu' hv' hF _ hu₀ hG
  refine ⟨K,b,hk,hkl,hkf,hb₀,hb₁.trans ?_,hb₂⟩
  refine le_trans ?_ (Nat.mul_le_mul_right _ (le_max_right 1 c))
  rw [show c = C*(1+Fintype.card I*N^3)^(Fintype.card J) from rfl,mul_assoc,pow_mul,←mul_pow]
  apply Nat.mul_le_mul_left
  refine Nat.pow_le_pow_left ?_ _
  calc
    _ ≤ d.natAbs^3 + Fintype.card I * (N*d.natAbs)^3 :=
      Nat.add_le_add_right (one_le_pow₀ hd'') _
    _ = _ := by ring

end
end ZilberPink.Coordinates.Intrinsic

/-!
# Intrinsic height from the native Lie denominator

The polarized projection onto each tensor Hodge space clears at
polynomial cost. Integral vectors in this space are themselves
Hodge vectors. Apply the lattice estimate, extract an independent
family and maximize over the fixed list of tensor formats.
-/

namespace ZilberPink.Coordinates.RationalAdvance

open Matrix Tensor EndHodge GradingProjector
noncomputable section

variable {r m k : ℕ} {w p : ℤ} {a : Fin r → ℤ} {B : Mat r}
local notation "W" => Word r m k

private theorem integral_of_span (hB : B.det ≠ 0)
    {x : W → ℂ} (hx : x ∈ Submodule.span ℂ (hodgeVectors w a B m k p)) (hi : IntegralVec x) :
    x ∈ hodgeVectors w a B m k p := by
  refine (mem_hodgeVectors_iff_eigen hB x).mpr ⟨hi,fun z hz => ?_⟩
  clear hi
  induction hx using Submodule.span_induction with
  | mem v hv => exact ((mem_hodgeVectors_iff_eigen hB v).mp hv).2 z hz
  | zero => rw [mulVec_zero,smul_zero]
  | add x y _ _ h g => rw [mulVec_add,h,g,smul_add]
  | smul t v _ h => rw [mulVec_smul,h,smul_comm]

private theorem pairBound_of_span (Q : Matrix (Fin r) (Fin r) ℚ)
    {S T : Set (W → ℂ)} (ht : T ⊆ S) (hs : Submodule.span ℂ S ≤ Submodule.span ℂ T)
    {H : ℕ} (hh : ∀ x ∈ T, (Tensor.pair m k Q x x).re ≤ (H:ℝ)^2) : PairBound Q S H := by
  classical
  obtain ⟨s,h,he,hi⟩ := exists_linearIndependent ℂ T
  letI := hi.finite
  letI := Fintype.ofFinite s
  let e := (Fintype.equivFin s).symm
  let b := fun i => (e i).val
  have hb : Set.range b = s := by
    ext v
    exact ⟨fun ⟨i,h'⟩ => h' ▸ (e i).property,fun hv => ⟨e.symm ⟨v,hv⟩,by simp [b]⟩⟩
  refine ⟨_,b,hi.comp e e.injective,fun i => ht (h (e i).property),fun i => hh _ (h (e i).property),?_⟩
  rw [hb,he]
  exact fun _ hv => hs (Submodule.subset_span hv)

private theorem length_exponent (C A D n : ℕ) :
    C*(A*D^(3*n))^(4*n) ≤ ((C*A^(4*n)+1)*D^(6*n^2))^2 := by
  have he : 3*n*(4*n) = 6*n^2*2 := by ring
  rw [mul_pow,mul_pow,←pow_mul,←pow_mul,he,←mul_assoc]
  exact Nat.mul_le_mul_right _ ((Nat.le_succ _).trans (le_self_pow₀ (by omega) (by decide)))

/-- The exponent uses the size of the largest padded tensor format. -/
def intrinsicExponent (w : ℤ) (a : Fin r → ℤ) : ℕ :=
  let f := basisFormats r (MatrixWords.characterDegree w a)
  6*(Fintype.card (Word r f.1 f.2))^2

theorem pairBound_of_denominator (Q : Matrix (Fin r) (Fin r) ℚ) (m k : ℕ) :
    ∃ C : ℕ, ∀ {w a B} (hB : Polarized w a Q B) (p : ℤ)
      (P : Projector (form Q) (subspace (lieSpace (rational_pointGroup w a B hB.basis))))
      (d : ℤ), d ≠ 0 → FixedSpan.Integral ((d:ℂ) • P.val) →
        PairBound Q (hodgeVectors w a B m k p) (C*d.natAbs^(6*(Fintype.card (Word r m k))^2)) := by
  let J := Word r m k
  let n := Fintype.card J
  let S := rho m k (Q.map (algebraMap ℚ ℂ))
  by_cases hS : S.det = 0
  · refine ⟨0,fun {_ _ _} hB => ?_⟩
    have hs : IsUnit S.det := (isUnit_iff_isUnit_det _).mp
      (rho_isUnit _ _ ((isUnit_iff_isUnit_det _).mpr hB.form_unit))
    exact (hs.ne_zero hS).elim
  obtain ⟨q,hq,R,hR⟩ := Intrinsic.integral_polarization Q m k
  obtain ⟨C,hc⟩ := ShortBasis.spanning S hS q hq R hR
  obtain ⟨A,ha⟩ := Intrinsic.tensor_projector Q m k
  refine ⟨C*A^(4*n)+1,?_⟩
  intro w a B hB p P d hd hi
  let H := Submodule.span ℂ (hodgeVectors w a B m k p)
  obtain ⟨K,b,hk,hl,hf,hb,hba,hbk⟩ := ha hB p P d hd hi
  choose L hL using hbk
  obtain ⟨T,ht,he,he',_⟩ := Intrinsic.frame hB
  let U := rho m k T
  have hu : IsUnit U.det := (isUnit_iff_isUnit_det _).mp
    (rho_isUnit _ _ ((isUnit_iff_isUnit_det _).mpr ht))
  have hx := hc H U hu.ne_zero (fun x hx => (Intrinsic.tensor_metric hB he he' x hx).1)
    K hk hl hf b hb L (Matrix.ext hL)
  refine pairBound_of_span Q ?_ hx ?_
  · rintro x ⟨z,rfl,hz,_⟩
    exact integral_of_span hB.basis hz (fun i => ⟨z i,rfl⟩)
  rintro x ⟨z,hz,_,hh⟩
  have hi' : IntegralVec x := fun i => ⟨z i,congrFun hz i⟩
  rw [hi'.real] at hh
  apply hh.trans
  rw [←Nat.cast_pow]
  exact Nat.cast_le.mpr ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hba _)).trans
    (length_exponent C A d.natAbs n))

theorem length_of_denominator (w : ℤ) (a : Fin r → ℤ) (Q : Matrix (Fin r) (Fin r) ℚ) :
    ∃ C : ℕ, ∀ {B} (hB : Polarized w a Q B)
      (P : Projector (form Q) (subspace (lieSpace (rational_pointGroup w a B hB.basis))))
      (d : ℤ), d ≠ 0 → FixedSpan.Integral ((d:ℂ) • P.val) →
        LengthBound w a Q B (C * d.natAbs ^ intrinsicExponent w a) := by
  let f := basisFormats r (MatrixWords.characterDegree w a)
  choose C hC using fun j => pairBound_of_denominator Q f.1 j
  let M := max 2 ((Finset.range (f.2+1)).sup C)
  refine ⟨M,fun {B} hB P d hd hi => ?_⟩
  have hn : 1 ≤ d.natAbs := Int.natAbs_pos.mpr hd
  refine ⟨(le_max_left _ _).trans (le_mul_of_one_le_right' (one_le_pow₀ hn)),fun j hj p => ?_⟩
  have hm : C j ≤ M := (Finset.le_sup (f:=C) (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))).trans
    (le_max_right _ _)
  have he : Fintype.card (Word r f.1 j) ≤ Fintype.card (Word r f.1 f.2) := by
    simp only [card_word]
    exact Nat.pow_le_pow_right (by positivity) hj
  exact (hC j hB p P d hd hi).mono (Nat.mul_le_mul hm
    (Nat.pow_le_pow_right hn (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left he _))))

variable {M : ModelObj} (V : Variation M.M r)

/-- One reference marking fixes the polarization. No compactness or
arithmetic hypothesis is imposed on the base or the subvariety. -/
theorem intrinsicHeight_le_lieDenominator :
    ∃ C : ℕ, ∀ Y : Subvariety M.X,
      V.intrinsicHeight Y ≤ C*(lieDenominator V Y)^intrinsicExponent V.weight V.label := by
  letI := M.M.pathConnected_points
  let x : M.X := Classical.choice inferInstance
  obtain ⟨C,hC⟩ := length_of_denominator V.weight V.label (V.Q x)
  refine ⟨C,fun Y => ?_⟩
  obtain ⟨z,hz,hm,P,d,hd,hi,he⟩ := lieDenominator_spec V Y
  let γ := PathConnectedSpace.somePath (M.M.point z) (M.M.point x)
  obtain ⟨P',hp⟩ := transport_projector V γ P
  have h := hC (V.polarized_transportedFrame γ) P' d hd ((hp d).mp hi)
  rw [he] at h
  exact V.intrinsicHeight_le Y ((V.intrinsicBound_transport_iff M.smooth hz hm
    (V.transportChange γ) (V.transportChange_integral γ) (V.transportChange_isometry γ) _).mpr h)

end
end ZilberPink.Coordinates.RationalAdvance
