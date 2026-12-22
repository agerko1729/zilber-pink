import ZilberPink.BKUDetectorFixed
import ZilberPink.HodgeKernel
import ZilberPink.PointBounds.TensorTests

/-!
# Polarized projection onto the span of integral Hodge vectors

Integral linear equations cut out the complex span. On this span
the tensor polarization and its adjoint agree with the positive
Weil metric, even for the padded representation of mixed degrees.
-/

namespace ZilberPink.Coordinates.Intrinsic

open Matrix Tensor
open scoped ComplexOrder
noncomputable section

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq J]

omit [DecidableEq J] in
theorem integral_kernel_span {F : Matrix I J ℂ} (hf : FixedSpan.Integral F)
    {S : Set (J → ℂ)} (hs : ∀ x, x ∈ S ↔ IntegralVec x ∧ F.mulVec x = 0) :
    Submodule.span ℂ S = F.mulVecLin.ker := by
  choose A he using hf
  let M : Matrix I J ℤ := A
  have hM : M.map (Int.castRingHom ℂ) = F := Matrix.ext he
  obtain ⟨c,hc⟩ := Finite.exists_le (fun p : I × J => |(M p.1 p.2:ℝ)|)
  obtain ⟨b,v,hv,_⟩ := IntegerKernel.bounded_basis M (max 0 c) (le_max_left _ _)
    (fun i j => (hc (i,j)).trans (le_max_right _ _))
  let K := IntegerKernel.kernel M
  have hk : K = F.mulVecLin.ker := by
    ext x
    change (M.map (Int.castRingHom ℂ)).mulVec x = 0 ↔ F.mulVec x = 0
    rw [hM]
  refine le_antisymm (Submodule.span_le.mpr fun x hx => ((hs x).mp hx).2) ?_
  have hb : Submodule.span ℂ (Set.range (K.subtype ∘ b)) = K := by
    rw [Set.range_comp,←Submodule.map_span,b.span_eq,Submodule.map_top,Submodule.range_subtype]
  rw [←hk,←hb]
  apply Submodule.span_mono
  rintro _ ⟨i,rfl⟩
  refine (hs _).mpr ⟨fun j => ⟨v i j,(hv i j).symm⟩,?_⟩
  exact (hk.le (b i).property)

theorem metric_projection (K : Submodule ℂ (J → ℂ)) (S U : Matrix J J ℂ)
    (hu : IsUnit U.det)
    (hs : ∀ x ∈ K, S.mulVec x = (Uᴴ*U).mulVec x ∧ Sᴴ.mulVec x = (Uᴴ*U).mulVec x) :
    ∃ P : Matrix J J ℂ, S*P = Pᴴ*S ∧ (∀ x, P.mulVec x ∈ K) ∧ ∀ x ∈ K, P.mulVec x = x := by
  let b := (Module.finBasis ℂ K).equivFun.symm
  let X := Matrix.toLin'.symm (K.subtype.comp b.toLinearMap)
  have hx (y) : X.mulVec y = (b y).val := by
    change Matrix.toLin' X y = _
    rw [show X = _ from rfl,LinearEquiv.apply_symm_apply]
    rfl
  have hg : ((U*X)ᴴ*(U*X)).PosDef := Matrix.PosDef.conjTranspose_mul_self _ (by
    intro x y h
    rw [←mulVec_mulVec,←mulVec_mulVec,hx,hx] at h
    exact b.injective (Subtype.val_injective (mulVec_injective_of_isUnit ((isUnit_iff_isUnit_det _).mpr hu) h)))
  have h₁ : S*X = (Uᴴ*U)*X := by
    refine Matrix.ext_iff_mulVec.mpr fun y => ?_
    rw [←mulVec_mulVec,←mulVec_mulVec,hx]
    exact (hs _ (b y).property).1
  have h₂ : Sᴴ*X = S*X := by
    refine Matrix.ext_iff_mulVec.mpr fun y => ?_
    rw [←mulVec_mulVec,←mulVec_mulVec,hx]
    exact (hs _ (b y).property).2.trans (hs _ (b y).property).1.symm
  let G := (U*X)ᴴ*(U*X)
  have he : Xᴴ*(S*X) = G := by simp only [h₁,G,conjTranspose_mul,Matrix.mul_assoc]
  have hi : G⁻¹ᴴ = G⁻¹ := hg.inv.1
  let P := X*G⁻¹*Xᴴ*S
  have hf : P*X = X := by
    rw [show P = X*G⁻¹*Xᴴ*S from rfl,Matrix.mul_assoc,Matrix.mul_assoc,he,Matrix.mul_assoc,
      nonsing_inv_mul G ((isUnit_iff_isUnit_det _).mp hg.isUnit),Matrix.mul_one]
  refine ⟨P,?_,fun x => ?_,fun x hx' => ?_⟩
  · simp only [P,conjTranspose_mul,conjTranspose_conjTranspose,hi,←Matrix.mul_assoc,h₂]
  · simp only [P,←mulVec_mulVec,hx]
    exact (b _).property
  obtain ⟨y,hy⟩ := b.surjective ⟨x,hx'⟩
  have he' : X.mulVec y = x := (hx y).trans (congrArg Subtype.val hy)
  rw [←he',mulVec_mulVec,hf]

variable {r m k : ℕ} {w p : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ} {B : Mat r}
local notation "W" => Word r m k
local notation "q" => Q.map (algebraMap ℚ ℂ)
local notation "D" => torusOperator w a B Complex.I
local notation "ρ" => rho m k

theorem integral_polarization (Q : Matrix (Fin r) (Fin r) ℚ) (m k : ℕ) :
    ∃ b : ℕ, 1 ≤ b ∧ ∃ S : Matrix (Word r m k) (Word r m k) ℤ,
      S.map (Int.castRingHom ℂ) = (b : ℂ) • rho m k (Q.map (algebraMap ℚ ℂ)) := by
  let R := rho m k (Q.map (algebraMap ℚ ℂ))
  let i := BKUDetector.emptyWord r m k
  have he : R i i = 1 := by
    have h := BKUDetector.emptyColumn (m := m) (k := k) (Q.map (algebraMap ℚ ℂ))
    rw [mulVec_single_one] at h
    simpa [i] using congrFun h i
  obtain ⟨c,hc,hR⟩ := clear_rho m k Q
  obtain ⟨d,hd⟩ := hR i i
  change (d:ℂ) = c * R i i at hd
  rw [he,mul_one] at hd
  subst c
  have hn : d ≠ 0 := by exact_mod_cast hc
  choose M hM using hR
  refine ⟨d.natAbs^2,one_le_pow₀ (Int.natAbs_pos.mpr hn),fun x y => d * M x y,?_⟩
  have hb : ((d.natAbs^2 : ℕ) : ℂ) = (d:ℂ)^2 := by
    rw [Nat.cast_pow,←Int.cast_natCast,Int.natCast_natAbs,←Int.cast_pow,sq_abs,Int.cast_pow]
  ext x y
  change ((d * M x y : ℤ) : ℂ) = ((d.natAbs^2 : ℕ) : ℂ) * R x y
  rw [hb,Int.cast_mul,hM]
  exact (mul_assoc _ _ _).symm.trans (by rw [pow_two])

theorem tensor_metric (hB : Polarized w a Q B)
    {T : Mat r} (he : Tᴴ*T = (q).transpose * D) (he' : Tᴴ*T = (D)ᴴ*q) :
    ∀ x ∈ Submodule.span ℂ (hodgeVectors w a B m k p),
        (ρ q).mulVec x = ((ρ T)ᴴ*ρ T).mulVec x ∧ (ρ q)ᴴ.mulVec x = ((ρ T)ᴴ*ρ T).mulVec x := by
  intro x hx
  induction hx using Submodule.span_induction with
  | zero => simp
  | add x y _ _ h g => simp only [mulVec_add,h.1,h.2,g.1,g.2,and_self]
  | smul t x _ h => simp only [mulVec_smul,h.1,h.2,and_self]
  | mem v hv =>
    have hf := hv.2.1.weil_fixed hB.basis
    have hd : (D)ᴴ = (D).transpose := by
      change ((D).map (starRingEnd ℂ)).transpose = _
      rw [torusOperator_conj hB]
    have hq : (q)ᴴ = (q).transpose := by ext; simp
    have h : (D).transpose * q * D = q := by
      rw [hB.torusOperator_pull Complex.I_ne_zero,←mul_zpow]
      simp
    rw [←rho_conjTranspose,←rho_conjTranspose,←rho_mul,hq]
    constructor
    · conv_lhs => rw [←h]
      rw [rho_mul,←mulVec_mulVec,hf,he',hd]
    · rw [he,rho_mul,←mulVec_mulVec,hf]

end
end ZilberPink.Coordinates.Intrinsic

/-!
# Clearing projection matrices on arbitrary finite index sets

The dual endomorphism representation occurs on the target side
of the infinitesimal tests. Inverse transpose transports the
metric identity to the dual.
-/

namespace ZilberPink.Coordinates.Intrinsic

open Matrix
open scoped Kronecker
noncomputable section
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

theorem dual_metric (S D U : Matrix I I ℂ) (h : Uᴴ*U = Dᴴ*S) :
    (U⁻¹.transpose)ᴴ*U⁻¹.transpose = (D⁻¹.transpose)ᴴ*S⁻¹.transpose := by
  have ht (A : Matrix I I ℂ) : A.transposeᴴ = Aᴴ.transpose := rfl
  simp only [ht,conjTranspose_nonsing_inv,←transpose_mul,←Matrix.mul_inv_rev,h]

theorem dual_unit (U : Matrix I I ℂ) (h : IsUnit U.det) :
    IsUnit U⁻¹.transpose.det := by
  rw [det_transpose]
  exact isUnit_nonsing_inv_det _ h

theorem kronecker_unit (U : Matrix I I ℂ) (T : Matrix J J ℂ)
    (hu : IsUnit U.det) (ht : IsUnit T.det) : IsUnit (U ⊗ₖ T).det := by
  apply isUnit_det_of_left_inverse (B := U⁻¹ ⊗ₖ T⁻¹)
  rw [←mul_kronecker_mul,nonsing_inv_mul _ hu,nonsing_inv_mul _ ht,one_kronecker_one]

/-- Transfer the polarized clearing estimate to a single test. -/
theorem test_denominator (J : Type) [Fintype J] [DecidableEq J] :
    ∃ C : ℕ, ∀ (S D U P : Matrix J J ℂ) (R L T : Matrix I I ℂ)
      (F G : Matrix I J ℂ),
      IsUnit S.det → IsUnit U.det → IsUnit T.det →
      Uᴴ*U = Dᴴ*S → Tᴴ*T = Lᴴ*R → F*D = L*F → G*U = T*F →
      S*P = Pᴴ*S → F*P = 0 → (∀ x, F.mulVec x = 0 → P.mulVec x = x) →
      ∀ (a b : ℂ), a ≠ 0 → b ≠ 0 → FixedSpan.Integral (a • S⁻¹) →
      FixedSpan.Integral (b • R) → FixedSpan.Integral F →
      ∀ H : ℕ, ‖a*b‖ ≤ H → (∀ i j, ‖G i j‖ ≤ H) →
      ∃ d : ℤ, d ≠ 0 ∧ d.natAbs ≤ C*(1+Fintype.card I * H^3)^(Fintype.card J) ∧
        FixedSpan.Integral ((d:ℂ) • P) := by
  let e := (Fintype.equivFin J).symm
  let f (A : Matrix J J ℂ) := A.submatrix e e
  let g (A : Matrix I J ℂ) := A.submatrix id e
  have hmul (A : Matrix I I ℂ) (B : Matrix I J ℂ) : A*g B = g (A*B) :=
    submatrix_mul_equiv A B id (Equiv.refl I) e
  obtain ⟨C,hC⟩ := polarized_denominator (Fintype.card J)
  refine ⟨C,fun S D U P R L T F G hS hU hT h₁ h₂ hf hg hp hfp hk a b ha hb ha' hb' hF H hH hG => ?_⟩
  have hS' : IsUnit (f S).det := by rwa [show f S = S.submatrix e e from rfl,det_submatrix_equiv_self]
  have hU' : IsUnit (f U).det := by rwa [show f U = U.submatrix e e from rfl,det_submatrix_equiv_self]
  have h₁' : (f U)ᴴ*f U = (f D)ᴴ*f S := by simp only [f,conjTranspose_submatrix,submatrix_mul_equiv,h₁]
  have hp' : f S*f P = (f P)ᴴ*f S := by simp only [f,conjTranspose_submatrix,submatrix_mul_equiv,hp]
  have hf' : g F*f D = L*g F := by rw [hmul,←hf]; exact submatrix_mul_equiv F D id e e
  have hg' : g G*f U = T*g F := by rw [hmul,←hg]; exact submatrix_mul_equiv G U id e e
  have hfp' : g F*f P = 0 := by simp [g,f,submatrix_mul_equiv,hfp]
  have hk' (x) (hx : (g F).mulVec x = 0) : (f P).mulVec x = x := by
    simp only [g,submatrix_mulVec_equiv,Function.comp_id] at hx
    simp only [f,submatrix_mulVec_equiv,hk _ hx]
    ext i
    simp
  have he : FixedSpan.Integral (a • (f S)⁻¹) := by
    rw [show f S = S.submatrix e e from rfl,inv_submatrix_equiv]
    exact fun i j => ha' (e i) (e j)
  obtain ⟨A,hA⟩ := integral_gram hb' he (F:=fun _ : Unit => g F) (fun _ i j => hF i (e j))
  obtain ⟨d,hd,hd',Z,hZ⟩ := hC (f S) (f D) (f U) (f P) R L T (fun _ : Unit => g F)
    (fun _ => g G) hS' hU' hT h₁' h₂ (fun _ => hf') (fun _ => hg') hp' (fun _ => hfp')
    (fun x hx => hk' x (hx ())) _ A (mul_ne_zero ha hb) hA H hH (fun _ i j => hG i (e j))
  refine ⟨d,hd,by simpa only [Fintype.card_unit,one_mul] using hd',fun i j => ?_⟩
  refine ⟨Z (e.symm i) (e.symm j),?_⟩
  have h := congrFun (congrFun hZ (e.symm i)) (e.symm j)
  simpa only [Matrix.map_apply,Matrix.smul_apply,f,submatrix_apply,Equiv.apply_symm_apply] using h

end
end ZilberPink.Coordinates.Intrinsic
