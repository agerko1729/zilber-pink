import ZilberPink.AATPairing
import ZilberPink.DetectorAnalytic
import ZilberPink.ENFiltration
import ZilberPink.ENPolarization
import ZilberPink.HodgeEigenspace
import ZilberPink.PointBounds.Kernel

/-!
# Infinitesimal tensor tests in different frames

Fix vectors u, v and a covector z. The test eliminates the common
eigenvalue by multiplying by z(u). It is linear in each argument.
-/

namespace ZilberPink.Coordinates.Intrinsic

open Matrix Tensor EndHodge
noncomputable section

variable {r m k : ℕ}
local notation "W" => Word r m k
local notation "E" => Fin (r*r)

private def diff (i j : W) :=
  fderiv ℂ (fun x : Vec (r*r) => rho m k (unpack x) i j) (pack 1)

def infinitesimal (m k : ℕ) (x : Vec (r*r)) : Matrix (Word r m k) (Word r m k) ℂ :=
  fun i j => diff i j x

private theorem derivative (x : Vec (r*r)) {f : ℝ → Mat r} (h₀ : f 0 = 1)
    (hd : ∀ i j, HasDerivAt (fun t => f t i j) (unpack x i j) 0) (i j : W) :
    HasDerivAt (fun t => rho m k (f t) i j) (infinitesimal m k x i j) 0 := by
  have ha : AnalyticAt ℂ (fun y : Vec (r*r) => rho m k (unpack y) i j) (pack 1) :=
    rho_analyticAt m k (fun _ _ => analyticAt_pi_iff.mp analyticAt_id _) i j
  have ht : HasDerivAt (fun t => pack (f t)) x 0 := hasDerivAt_pi.mpr fun s => by
    obtain ⟨a,b,rfl⟩ := exists_index s
    simpa only [pack_index,unpack] using hd a b
  have h := (ha.differentiableAt.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt_of_eq 0 ht (by rw [h₀])
  simpa only [Function.comp_def,unpack_pack,infinitesimal,diff] using h

theorem flow (x : Vec (r*r)) (v : W → ℂ) (i : W) :
    HasDerivAt (fun t => (rho m k (expFlow (unpack x) t)).mulVec v i)
      ((infinitesimal m k x).mulVec v i) 0 :=
  HasDerivAt.fun_sum fun j _ => (derivative x (expFlow_zero _) (expFlow_deriv _) i j).mul_const _

private theorem infinitesimal_change (x : Vec (r*r)) (T : Mat r) (h : IsUnit T.det) :
    infinitesimal m k ((action T).mulVec x) * rho m k T = rho m k T * infinitesimal m k x := by
  let g := expFlow (unpack x)
  let f := fun t => T * g t * T⁻¹
  have h₀ : f 0 = 1 := by rw [show f 0 = T * expFlow _ 0 * T⁻¹ from rfl,expFlow_zero,mul_one,mul_nonsing_inv _ h]
  have hd (i j) : HasDerivAt (fun t => f t i j) (unpack ((action T).mulVec x) i j) 0 := by
    rw [action,unpack_mulVec]
    simp only [f,g,Matrix.mul_apply]
    exact HasDerivAt.fun_sum fun a _ => (HasDerivAt.fun_sum fun b _ =>
      (expFlow_deriv (unpack x) b a).const_mul (T i b)).mul_const (T⁻¹ a j)
  ext i j
  have hl : HasDerivAt (fun t => (rho m k (f t) * rho m k T) i j)
      ((infinitesimal m k ((action T).mulVec x) * rho m k T) i j) 0 :=
    HasDerivAt.fun_sum fun a _ => (derivative _ h₀ hd i a).mul_const _
  have hr : HasDerivAt (fun t => (rho m k T * rho m k (g t)) i j)
      ((rho m k T * infinitesimal m k x) i j) 0 :=
    HasDerivAt.fun_sum fun a _ => (derivative x (expFlow_zero _) (expFlow_deriv _) a j).const_mul _
  have he (t) : rho m k (f t) * rho m k T = rho m k T * rho m k (g t) := by
    rw [←rho_mul,←rho_mul,show f t = T*g t*T⁻¹ from rfl,mul_assoc,nonsing_inv_mul _ h,mul_one]
  simp only [he] at hl
  exact hl.unique hr

theorem integral_diff (s : E) :
    ∃ A : Matrix W W ℤ, A.map (Int.castRingHom ℂ) = infinitesimal m k (Pi.single s 1) := by
  let X : Matrix (Fin r) (Fin r) ℤ := unpack (Pi.single s 1)
  have he : X.map (Int.castRingHom ℂ) = unpack (Pi.single s 1) := by
    ext i j
    simp [X,unpack,Pi.single_apply,apply_ite]
  obtain ⟨A,_,h⟩ := exists_integral_tensor_derivative m k X (H := 1) (by
    intro i j
    simp only [X,unpack,Pi.single_apply]
    split <;> simp)
  rw [he] at h
  exact ⟨A,Matrix.ext_iff_mulVec.mpr fun v => funext fun i => (h v i).unique (flow _ v i)⟩

def probe (z u v : W → ℂ) : Matrix W E ℂ := fun i s =>
  let A := infinitesimal m k (Pi.single s 1)
  (z ⬝ᵥ u) * A.mulVec v i - (z ⬝ᵥ A.mulVec u) * v i

theorem probe_apply (z u v : W → ℂ) (x : Vec (r*r)) :
    (probe z u v).mulVec x =
      (z ⬝ᵥ u) • (infinitesimal m k x).mulVec v - (z ⬝ᵥ (infinitesimal m k x).mulVec u) • v := by
  let L : (E → ℂ) →ₗ[ℂ] (W → ℂ) := LinearMap.pi fun i =>
    (z ⬝ᵥ u) • ∑ j, v j • (diff i j).toLinearMap -
      v i • ∑ a, z a • ∑ j, u j • (diff a j).toLinearMap
  have he (y : Vec (r*r)) (i : W) : L y i =
      (z ⬝ᵥ u) * (infinitesimal m k y).mulVec v i - (z ⬝ᵥ (infinitesimal m k y).mulVec u) * v i := by
    simp only [L,LinearMap.pi_apply,LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.sum_apply,
      smul_eq_mul,Matrix.mulVec,dotProduct,infinitesimal]
    simp only [mul_comm]
    rfl
  have hx : x = ∑ i, x i • Pi.single i (1:ℂ) := by ext j; simp [Finset.sum_apply,Pi.single_apply]
  have hl : (probe z u v).mulVecLin x = L x := by
    rw [hx,map_sum,map_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [map_smul,map_smul]
    congr 1
    change (probe z u v).mulVec (Pi.single s 1) = _
    rw [mulVec_single_one]
    exact funext fun i => (he _ i).symm
  exact hl.trans (funext (he x))

theorem probe_change (z z' u v : W → ℂ) (T : Mat r) (h : IsUnit T.det)
    (hz : (rho m k T).transpose.mulVec z' = z) :
    probe z' ((rho m k T).mulVec u) ((rho m k T).mulVec v) * action T = rho m k T * probe z u v := by
  have hh (t) : z' ⬝ᵥ (rho m k T).mulVec t = z ⬝ᵥ t := by
    rw [←hz,dotProduct_comm _ t,dotProduct_transpose_mulVec]
  refine Matrix.ext_iff_mulVec.mpr fun x => ?_
  have he (t) : (infinitesimal m k ((action T).mulVec x)).mulVec ((rho m k T).mulVec t) =
      (rho m k T).mulVec ((infinitesimal m k x).mulVec t) := by
    rw [mulVec_mulVec,mulVec_mulVec,infinitesimal_change _ T h]
  rw [←mulVec_mulVec,←mulVec_mulVec,probe_apply,probe_apply,he,he,hh,hh,mulVec_sub,mulVec_smul,mulVec_smul]

end
end ZilberPink.Coordinates.Intrinsic

/-!
# Clearing the tensor tests and bounding them in a different frame
-/

namespace ZilberPink.Coordinates.Intrinsic

open Matrix Tensor EndHodge FixedSpan
noncomputable section

variable {r m k : ℕ} {I J K : Type}
local notation "W" => Word r m k
private abbrev Z := (Int.castRingHom ℂ).range

private theorem integral_dot [Fintype I] {u v : I → ℂ} (hu : IntegralVec u) (hv : IntegralVec v) :
    u ⬝ᵥ v ∈ Z :=
  Subring.sum_mem _ fun i _ => Subring.mul_mem _ (hu i) (hv i)

private theorem integral_mul [Fintype J] {A : Matrix I J ℂ} {B : Matrix J K ℂ}
    (ha : Integral A) (hb : Integral B) : Integral (A*B) :=
  fun i j => integral_dot (ha i) (fun t => hb t j)

theorem integral_probe {z u v : W → ℂ} (hz : IntegralVec z) (hu : IntegralVec u) (hv : IntegralVec v) :
    Integral (probe z u v) := by
  intro i s
  obtain ⟨A,hA⟩ := integral_diff (m := m) (k := k) s
  have h (x : W → ℂ) (hx : IntegralVec x) :
      IntegralVec ((infinitesimal m k (Pi.single s 1)).mulVec x) := by
    rw [←hA]
    exact fun t => integral_dot (fun j => ⟨A t j,rfl⟩) hx
  exact Subring.sub_mem Z (Subring.mul_mem Z (integral_dot hz hu) (h _ hv i))
    (Subring.mul_mem Z (integral_dot hz (h _ hu)) (hv i))

theorem integral_covector [Fintype J] {R : Matrix J J ℂ} {c : ℂ} (hR : Integral (c • R))
    {u : J → ℂ} (hu : IntegralVec u) : IntegralVec (c • R.transpose.mulVec u) := by
  rw [←smul_mulVec]
  exact fun i => integral_dot (fun j => hR j i) hu

theorem integral_gram [Fintype I] [Fintype J] [Fintype K]
    {R : Matrix J J ℂ} {S : Matrix K K ℂ} {F : I → Matrix J K ℂ}
    {c e : ℂ} (hR : Integral (c • R)) (hS : Integral (e • S)) (hF : ∀ i, Integral (F i)) :
    ∃ A : Matrix K K ℤ, A.map (Int.castRingHom ℂ) = (e*c) • ∑ i, S*(F i)ᴴ*R*F i := by
  have hi (i) : Integral ((e*c) • (S*(F i)ᴴ*R*F i)) := by
    have hf : Integral (F i)ᴴ := by
      intro s t
      obtain ⟨z,hz⟩ := hF i t s
      exact ⟨z,by simp [conjTranspose_apply,←hz]⟩
    have h := integral_mul (integral_mul (integral_mul hS hf) hR) (hF i)
    simpa only [Matrix.smul_mul,Matrix.mul_smul,smul_smul,mul_comm] using h
  have h : Integral ((e*c) • ∑ i, S*(F i)ᴴ*R*F i) := by
    rw [Finset.smul_sum]
    intro s t
    rw [Matrix.sum_apply]
    exact Subring.sum_mem Z fun i _ => hi i s t
  choose A hA using h
  exact ⟨A,Matrix.ext hA⟩

theorem clear_rho (m k : ℕ) (Q : Matrix (Fin r) (Fin r) ℚ) :
    ∃ c : ℂ, c ≠ 0 ∧ Integral (c • rho m k (Q.map (algebraMap ℚ ℂ))) := by
  let R := (algebraMap ℚ ℂ).range
  apply FixedSpan.clear
  intro i j
  change _ ∈ R
  unfold rho Plucker.power
  apply Subring.prod_mem
  intro l _
  unfold Stack.block
  split
  · apply Subring.prod_mem
    intro t _
    have hp (a b : Option (Fin r)) : pad (Q.map (algebraMap ℚ ℂ)) a b ∈ R := by
      cases a <;> cases b
      · exact R.one_mem
      · exact R.zero_mem
      · exact R.zero_mem
      · exact ⟨_,rfl⟩
    exact hp _ _
  · exact R.zero_mem

private theorem dot_bound [Fintype I] {u v : I → ℂ} {H L : ℕ}
    (hu : ∀ i, ‖u i‖ ≤ H) (hv : ∀ i, ‖v i‖ ≤ L) :
    ‖u ⬝ᵥ v‖ ≤ (Fintype.card I * H * L : ℕ) := by
  calc
    _ ≤ ∑ _ : I, (H : ℝ) * L := norm_sum_le_of_le _ fun i _ => by
      rw [norm_mul]
      exact mul_le_mul (hu i) (hv i) (norm_nonneg _) (Nat.cast_nonneg _)
    _ = _ := by simp [mul_assoc]

theorem probe_bound (r m k : ℕ) (c : ℂ) :
    ∃ C : ℕ, ∀ (u v : Word r m k → ℂ) (H : ℕ),
      (∀ i, ‖u i‖ ≤ H) → (∀ i, ‖v i‖ ≤ H) →
      ∀ i j, ‖probe (c • star u) u v i j‖ ≤ (C * H^3 : ℕ) := by
  let N := Fintype.card (Word r m k)
  let A := fun s : Fin (r*r) => infinitesimal m k (Pi.single s 1)
  obtain ⟨b,hb⟩ := exists_nat_ge ‖c‖
  obtain ⟨L,hL⟩ := Finite.exists_le (fun t : Fin (r*r) × Word r m k × Word r m k =>
    ⌈‖A t.1 t.2.1 t.2.2‖⌉₊)
  refine ⟨2*N^2*b*L,fun u v H hu hv i j => ?_⟩
  have hz (t) : ‖(c • star u) t‖ ≤ (b * H : ℕ) := by
    rw [Pi.smul_apply,smul_eq_mul,norm_mul,Pi.star_apply,norm_star,Nat.cast_mul]
    exact mul_le_mul hb (hu t) (norm_nonneg _) (Nat.cast_nonneg _)
  have ha (x : Word r m k → ℂ) (hx : ∀ t, ‖x t‖ ≤ H) (t) :
      ‖(A j).mulVec x t‖ ≤ (N*L*H : ℕ) := by
    apply dot_bound _ hx
    exact fun l => (Nat.le_ceil _).trans (Nat.cast_le.mpr (hL (j,t,l)))
  have h₁ := mul_le_mul (dot_bound hz hu) (ha v hv i) (norm_nonneg _) (Nat.cast_nonneg _)
  have h₂ := mul_le_mul (dot_bound hz (ha u hu)) (hv i) (norm_nonneg _) (Nat.cast_nonneg _)
  unfold probe
  apply (norm_sub_le _ _).trans
  rw [norm_mul,norm_mul]
  refine (add_le_add h₁ h₂).trans_eq ?_
  unfold N
  push_cast
  ring

end
end ZilberPink.Coordinates.Intrinsic

/-!
# Normalizing a polarized tensor space

A square root of the Weil metric gives simultaneous orthonormal
coordinates on all tensor representations and on endomorphisms.
-/

namespace ZilberPink.Coordinates.Intrinsic

open Matrix Tensor EndHodge
open scoped ComplexOrder MatrixOrder
noncomputable section

variable {r m k : ℕ} {Q : Matrix (Fin r) (Fin r) ℚ} {a : Fin r → ℤ} {w p : ℤ} {B : Mat r}
local notation "q" => Q.map (algebraMap ℚ ℂ)
local notation "W" => torusOperator w a B Complex.I
local notation "ρ" => rho m k

private theorem action_star {T : Mat r} (ht : IsUnit T.det) : action Tᴴ = (action T)ᴴ := by
  change action (T.map (starRingEnd ℂ)).transpose = ((action T).map (starRingEnd ℂ)).transpose
  rw [action_transpose,action_map_hom _ ht.ne_zero]

theorem frame (hB : Polarized w a Q B) :
    ∃ T : Mat r, IsUnit T.det ∧ Tᴴ*T = (q).transpose * W ∧ Tᴴ*T = Wᴴ*q ∧
      (action T)ᴴ * action T = (action W)ᴴ * (form Q).map (algebraMap ℚ ℂ) := by
  obtain ⟨T,ht,he⟩ := CStarAlgebra.isStrictlyPositive_iff_eq_star_mul_self.mp (weil_posDef hB).isStrictlyPositive
  change (q).transpose * W = Tᴴ*T at he
  have hq : (q).transposeᴴ = q := by ext i j; simp
  have hd : Tᴴ*T = Wᴴ*q := by rw [←hq,←conjTranspose_mul,he,conjTranspose_mul,conjTranspose_conjTranspose]
  have hw : IsUnit (W).det := isUnit_iff_ne_zero.mpr (torus_invertible w a B hB.basis
    (torusOperator_mem w a B hB.basis Complex.I_ne_zero))
  have h := (isUnit_iff_isUnit_det _).mp ht
  refine ⟨T,h,he.symm,hd,?_⟩
  rw [form_map hB.nondegenerate,←action_star h,←action_star hw,←action_mul,←action_mul,hd]

set_option maxHeartbeats 1000000 in
theorem covector_fixed (hB : Polarized w a Q B) {v : Word r m k → ℂ}
    (hv : v ∈ hodgeVectors w a B m k p) :
    (ρ W).transpose.mulVec ((ρ q).transpose.mulVec v) = (ρ q).transpose.mulVec v := by
  have he : (W).transpose * q * W = q := by
    rw [hB.torusOperator_pull Complex.I_ne_zero,←mul_zpow]
    simp
  have hh : (ρ W).transpose * (ρ q).transpose * ρ W = (ρ q).transpose := by
    have h := congrArg (fun X => (ρ X).transpose) he
    simpa only [rho_mul,rho_transpose,transpose_mul,transpose_transpose,Matrix.mul_assoc] using h
  have h := congrArg (fun A => A.mulVec v) hh
  simpa only [← mulVec_mulVec,hv.2.1.weil_fixed hB.basis] using h

theorem tensor_frame (hB : Polarized w a Q B) {v : Word r m k → ℂ}
    (hv : v ∈ hodgeVectors w a B m k p) {T : Mat r} (hT : Tᴴ*T = (q).transpose * W) :
    (ρ T).transpose.mulVec (star ((ρ T).mulVec v)) = (ρ q).transpose.mulVec v ∧
      (Tensor.pair m k Q v v).re = ∑ i, ‖(ρ T).mulVec v i‖^2 := by
  have he : ((ρ T)ᴴ * ρ T).mulVec v = (ρ q).transpose.mulVec v := by
    rw [←rho_conjTranspose,←rho_mul,hT,rho_mul,rho_transpose,←mulVec_mulVec,hv.2.1.weil_fixed hB.basis]
  constructor
  · have hq : (q).map (starRingEnd ℂ) = q := by ext i j; simp
    have hs {J : Type} [Fintype J] (A : Matrix J J ℂ) (x : J → ℂ) :
        star (A.mulVec x) = (A.map (starRingEnd ℂ)).mulVec (star x) :=
      funext fun i => (starRingEnd ℂ).map_mulVec A x i
    have h := congrArg star he
    rw [←mulVec_mulVec,hs,hs (ρ q).transpose,hv.1.real,transpose_map,rho_real m k hq] at h
    have ht : ((ρ T)ᴴ).map (starRingEnd ℂ) = (ρ T).transpose := by ext i j; simp
    rwa [ht] at h
  · rw [←gram_size,he,hv.1.real,dotProduct_transpose_mulVec]
    rfl

end
end ZilberPink.Coordinates.Intrinsic
