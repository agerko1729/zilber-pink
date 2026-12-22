import ZilberPink.BKUDetectorFixed
import ZilberPink.GradingProjectorAction
import ZilberPink.IntegralEigenvalue
import ZilberPink.PointBounds.TensorTests

/-!
# Testing Hodge tensors with the point Lie projector

A nonzero Hodge vector identifies a common character. On integral
generators the infinitesimal character is an integer. Its value
can also be computed using any covector taking value one.
-/

namespace ZilberPink.Coordinates.Intrinsic

open Matrix Tensor EndHodge GradingProjector
open scoped Kronecker
noncomputable section

variable {r m k : ℕ} {w p : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ} {B : Mat r}
local notation "W" => Word r m k
local notation "E" => Fin (r*r)

private def residual (z u : W → ℂ) (x : Vec (r*r)) : Matrix W W ℂ :=
  (z ⬝ᵥ u) • infinitesimal m k x - (z ⬝ᵥ (infinitesimal m k x).mulVec u) • 1

def vectorTest (z u : W → ℂ) (A : Mat (r*r)) : Matrix (E × W) W ℂ :=
  fun i j => residual z u (A.col i.1) i.2 j

theorem test_apply (z u v : W → ℂ) (A : Mat (r*r)) (s : E) (i : W) :
    (vectorTest z u A).mulVec v (s,i) = (probe z u v * A) i s := by
  change (residual z u (A.col s)).mulVec v i = (probe z u v).mulVec (A.col s) i
  rw [probe_apply,residual,sub_mulVec,smul_mulVec,smul_mulVec,one_mulVec]

theorem test_change (z z' u : W → ℂ) (A A' : Mat (r*r)) (T : Mat r) (h : IsUnit T.det)
    (hz : (rho m k T).transpose.mulVec z' = z) (ha : A' * action T = action T * A) :
    vectorTest z' ((rho m k T).mulVec u) A' * rho m k T =
      ((action T)⁻¹.transpose ⊗ₖ rho m k T) * vectorTest z u A := by
  have ht : IsUnit (action T).det := isUnit_iff_ne_zero.mpr (action_det_ne h.ne_zero)
  refine Matrix.ext_iff_mulVec.mpr fun v => ?_
  rw [←mulVec_mulVec,←mulVec_mulVec]
  have he : probe z' ((rho m k T).mulVec u) ((rho m k T).mulVec v) * A' =
      rho m k T * (probe z u v * A) * (action T)⁻¹ := by
    have hh : probe z' ((rho m k T).mulVec u) ((rho m k T).mulVec v) * A' * action T =
        rho m k T * (probe z u v * A) := by
      rw [Matrix.mul_assoc,ha,←Matrix.mul_assoc,probe_change _ _ _ _ T h hz,Matrix.mul_assoc]
    rw [←hh,mul_nonsing_inv_cancel_right _ _ ht]
  funext ⟨s,i⟩
  rw [test_apply,he]
  change _ = ∑ t : E × W, (action T)⁻¹ t.1 s * rho m k T i t.2 * (vectorTest z u A).mulVec v t
  rw [Fintype.sum_prod_type]
  simp only [test_apply]
  change (∑ t, (∑ j, rho m k T i j * (probe z u v * A) j t) * (action T)⁻¹ t s) = _
  simp only [Finset.mul_sum,mul_comm,mul_assoc]

private theorem integral_action {x : Vec (r*r)} (hx : IntegralVec x) :
    FixedSpan.Integral (infinitesimal m k x) := by
  choose M hM using fun i j : Fin r => hx (Segre.index i j)
  let X : Matrix (Fin r) (Fin r) ℤ := M
  have he : X.map (Int.castRingHom ℂ) = unpack x := Matrix.ext hM
  obtain ⟨c,hc⟩ := Finite.exists_le (fun t : Fin r × Fin r => ‖(X t.1 t.2 : ℂ)‖)
  obtain ⟨A,_,hd⟩ := exists_integral_tensor_derivative m k X (fun i j => hc (i,j))
  rw [he] at hd
  have hh : A.map (Int.castRingHom ℂ) = infinitesimal m k x :=
    Matrix.ext_iff_mulVec.mpr fun v => funext fun i => (hd v i).unique (flow _ v i)
  rw [←hh]
  exact fun i j => ⟨A i j,rfl⟩

private theorem hodge_of_eigen (hB : Polarized w a Q B) {u : W → ℂ} (hi : IntegralVec u)
    (he : ∀ x ∈ subspace (lieSpace (rational_pointGroup w a B hB.basis)),
      ∃ c : ℂ, (infinitesimal m k x).mulVec u = c • u) :
    ∃ p, u ∈ hodgeVectors w a B m k p := by
  by_cases hn : u = 0
  · exact ⟨0,hi,by simp [hn,Tensor.Balanced],by simp [hn,HomogeneousWeight]⟩
  let G := {T : Mat r | T.det ≠ 0 ∧ ∃ c : ℂ, c ≠ 0 ∧ (rho m k T).mulVec u = c • u}
  have hG : RationalGroup G := by
    simpa only [forall_const] using rational_common_scalar (fun _ : Fin 1 => u) (fun _ => hi)
  let D : LineDetector G := ⟨m,k,u,hi,hn,fun _ => Iff.rfl⟩
  have hl : lieSpace (rational_pointGroup w a B hB.basis) ≤ lieSpace hG := by
    intro X hX
    obtain ⟨c,hc⟩ := he (pack X) (by rwa [mem_subspace,unpack_pack])
    refine (D.mem_lieSpace_iff hG X).mpr ⟨c,fun i => ?_⟩
    have h := flow (pack X) u i
    rw [unpack_pack,hc] at h
    exact h
  have ht := (torus_le_pointGroup w a B).trans (hG.pointGroup_subset_of_lie hB.basis hl)
  obtain ⟨p,hp⟩ := D.exists_homogeneousWeight hB.basis ht
  exact ⟨p,hi,D.balanced_of_torus hB ht,hp⟩

/-- The character also determines total weight, since the sum of two
integral vectors with that character must be homogeneous. -/
private theorem same_weight {u v : W → ℂ} {s t : ℤ} (hn : v ≠ 0)
    (hu : HomogeneousWeight w s u) (hv : HomogeneousWeight w p v)
    (hh : HomogeneousWeight w t (u+v)) : HomogeneousWeight w p u := by
  intro i hi
  by_contra h
  obtain ⟨j,hj⟩ : ∃ j, v j ≠ 0 := by
    by_contra! hz
    exact hn (funext hz)
  have hsp : s ≠ p := fun e => h ((hu i hi).trans e)
  have h₁ : u j = 0 := by
    by_contra hz
    exact hsp ((hu j hz).symm.trans (hv j hj))
  have h₂ : v i = 0 := by
    by_contra hz
    exact h (hv i hz)
  exact h ((hh i (by simpa [h₂])).trans ((hh j (by simpa [h₁])).symm.trans (hv j hj)))

/-- An integral test for a fixed total weight. The normalization of
`z` and `l` is arbitrary, so the same equations can be estimated
in a polarization frame. -/
theorem vector_kernel (hB : Polarized w a Q B)
    (P : Projector (form Q) (subspace (lieSpace (rational_pointGroup w a B hB.basis))))
    {d : ℂ} (hd : d ≠ 0) (hi : FixedSpan.Integral (d • P.val))
    {v : W → ℂ} (hv : v ∈ hodgeVectors w a B m k p) (hn : v ≠ 0)
    (z : W → ℂ) (l : ℂ) (hz : z ⬝ᵥ (l • v) = 1) :
    let F := vectorTest z (l • v) (d • P.val)
    FixedSpan.Integral F ∧ ∀ u, u ∈ hodgeVectors w a B m k p ↔ IntegralVec u ∧ F.mulVec u = 0 := by
  let U := subspace (lieSpace (rational_pointGroup w a B hB.basis))
  let A := d • P.val
  let F := vectorTest z (l • v) A
  let c := fun x => z ⬝ᵥ (infinitesimal m k x).mulVec (l • v)
  have hc (x) (hx : x ∈ U) (u) (hu : u ∈ hodgeVectors w a B m k p) :
      (infinitesimal m k x).mulVec u = c x • u := by
    obtain ⟨a,ha⟩ := common_eigenvalue_of_hodgeVectors hB.basis hv hn hx (flow x)
    rw [ha u hu,show c x = z ⬝ᵥ (infinitesimal m k x).mulVec (l • v) from rfl,mulVec_smul,ha v hv,smul_comm,dotProduct_smul,hz,smul_eq_mul,mul_one]
  have hA (s : E) : A.col s ∈ U := by
    rw [←mulVec_single_one,show A = d • P.val from rfl,smul_mulVec]
    exact U.smul_mem d (P.lands _)
  have hf (u) (hu : u ∈ hodgeVectors w a B m k p) : F.mulVec u = 0 := by
    funext ⟨s,i⟩
    change (residual z (l • v) (A.col s)).mulVec u i = 0
    rw [residual,hz,one_smul,sub_mulVec,smul_mulVec,one_mulVec,hc _ (hA s) u hu,sub_self]
    rfl
  have he (u) (hu : IntegralVec u) (hk : F.mulVec u = 0) : ∃ t, u ∈ hodgeVectors w a B m k t := by
    refine hodge_of_eigen hB hu fun x hx => ⟨c x,?_⟩
    have hh : probe z (l • v) u * A = 0 := by
      ext i s
      rw [←test_apply]
      exact congrFun hk (s,i)
    have h : (probe z (l • v) u * A).mulVec x = 0 := by rw [hh,zero_mulVec]
    rw [←mulVec_mulVec,show A = d • P.val from rfl,smul_mulVec,P.fixes x hx,mulVec_smul,
      smul_eq_zero,probe_apply,hz,one_smul,sub_eq_zero] at h
    exact h.resolve_left hd
  refine ⟨?_,fun u => ⟨fun h => ⟨h.1,hf u h⟩,?_⟩⟩
  · rintro ⟨s,i⟩ j
    have ha := integral_action (m:=m) (k:=k) (x:=A.col s) (fun t => hi t s)
    obtain ⟨b,hb⟩ := integral_eigenvalue ha hv.1 hn (hc _ (hA s) v hv)
    obtain ⟨n,hh⟩ := ha i j
    change ∃ y : ℤ, (y:ℂ) = (residual z (l • v) (A.col s)) i j
    rw [residual,hz,one_smul]
    change ∃ y : ℤ, (y:ℂ) = _ - c (A.col s) * (1:Matrix W W ℂ) i j
    refine ⟨n - b * (1:Matrix W W ℤ) i j,?_⟩
    rw [Int.cast_sub,Int.cast_mul,hb,hh]
    by_cases h : i = j <;> simp [Matrix.one_apply,h]
  rintro ⟨hu,hk⟩
  obtain ⟨s,hs⟩ := he u hu hk
  have hh : IntegralVec (u+v) := fun i => (Int.castRingHom ℂ).range.add_mem (hu i) (hv.1 i)
  obtain ⟨t,ht⟩ := he (u+v) hh (by rw [mulVec_add,hk,hf v hv,add_zero])
  exact ⟨hu,hs.2.1,same_weight hn hs.2.2 hv.2.2 ht.2.2⟩

/-- In total weight zero the empty word forces the character to
vanish. No projective correction is needed. -/
theorem neutral_kernel (hB : Polarized w a Q B)
    (P : Projector (form Q) (subspace (lieSpace (rational_pointGroup w a B hB.basis))))
    {d : ℂ} (hd : d ≠ 0) (hi : FixedSpan.Integral (d • P.val)) (v : W → ℂ) :
    v ∈ hodgeVectors w a B m k 0 ↔
      IntegralVec v ∧ ∀ s, (infinitesimal m k ((d • P.val).col s)).mulVec v = 0 := by
  let i := BKUDetector.emptyWord r m k
  let u : W → ℂ := Pi.single i 1
  have hn : u ≠ 0 := fun h => by simpa [u] using congrFun h i
  have hu : u ∈ hodgeVectors w a B m k 0 := by
    apply (mem_hodgeVectors_iff_eigen hB.basis u).mpr
    refine ⟨fun j => ?_,fun z _ => ?_⟩
    · by_cases h : j = i
      · exact ⟨1,by simp [u,h]⟩
      · exact ⟨0,by simp [u,h]⟩
    rw [zpow_zero,one_smul]
    exact BKUDetector.emptyColumn _
  have hz : u ⬝ᵥ u = 1 := by simp [u,dotProduct_single]
  have hh (x : Vec (r*r)) : (infinitesimal m k x).mulVec u = 0 := by
    funext j
    have h := flow x u j
    have he (t : ℝ) : (rho m k (expFlow (unpack x) t)).mulVec u = u := BKUDetector.emptyColumn _
    simp only [he] at h
    exact h.unique (hasDerivAt_const _ _)
  obtain ⟨_,he⟩ := vector_kernel hB P hd hi hu hn u 1 (by rwa [one_smul])
  rw [he,one_smul]
  have hr (s : E) (j : W) : (vectorTest u u (d • P.val)).mulVec v (s,j) =
      (infinitesimal m k ((d • P.val).col s)).mulVec v j := by
    rw [test_apply]
    change (probe u u v).mulVec ((d • P.val).col s) j = _
    rw [probe_apply,hz,hh,dotProduct_zero,one_smul,zero_smul,sub_zero]
  exact and_congr_right fun _ =>
    ⟨fun h s => funext fun j => (hr s j).symm.trans (congrFun h (s,j)),
      fun h => funext fun ⟨s,j⟩ => (hr s j).trans (congrFun (h s) j)⟩

end
end ZilberPink.Coordinates.Intrinsic

/-!
# Uniform estimates in polarization frames

The Lie projector becomes Hermitian after the Weil metric is
normalized. No condition number of the change of frame enters
the bound on its coefficients.
-/

namespace ZilberPink.Coordinates.Intrinsic

open Matrix Tensor EndHodge GradingProjector
noncomputable section
variable {I : Type} [Fintype I]

private theorem star_dot (u : I → ℂ) :
    star u ⬝ᵥ u = ((∑ i, ‖u i‖^2 : ℝ):ℂ) := by
  rw [Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  change (starRingEnd ℂ) (u i) * u i = _
  rw [mul_comm,Complex.mul_conj,Complex.sq_norm]

private theorem unit_bound (u : I → ℂ) (h : star u ⬝ᵥ u = 1) (i : I) :
    ‖u i‖ ≤ 1 := by
  rw [star_dot,←Complex.ofReal_one,Complex.ofReal_inj] at h
  have hh := Finset.single_le_sum (f:=fun j => ‖u j‖^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  rw [h] at hh
  nlinarith only [hh]

private theorem normalize (u : I → ℂ) (hu : u ≠ 0) :
    ∃ l : ℝ, star ((l:ℂ) • u) ⬝ᵥ ((l:ℂ) • u) = 1 := by
  let c := ∑ i, ‖u i‖^2
  have hc : 0 < c := by
    obtain ⟨i,hi⟩ : ∃ i, u i ≠ 0 := by
      by_contra! hz
      exact hu (funext hz)
    exact lt_of_lt_of_le (sq_pos_of_pos (norm_pos_iff.mpr hi))
      (Finset.single_le_sum (f:=fun j => ‖u j‖^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i))
  let l := (Real.sqrt c)⁻¹
  have hl : l*l*c = 1 := by
    rw [←pow_two,show l = (Real.sqrt c)⁻¹ from rfl,inv_pow,Real.sq_sqrt hc.le,inv_mul_cancel₀ hc.ne']
  refine ⟨l,?_⟩
  rw [star_smul,smul_dotProduct,dotProduct_smul,star_dot]
  change (starRingEnd ℂ) (l:ℂ) * ((l:ℂ) * (c:ℂ)) = 1
  rw [Complex.conj_ofReal,←mul_assoc]
  exact_mod_cast hl

private theorem projection_bound (P : Matrix I I ℂ) (hp : Pᴴ*P = P) (i j : I) :
    ‖P i j‖ ≤ 1 := by
  have h : ∑ k, ‖P k j‖^2 = (P j j).re := by
    have hh : star (P.col j) ⬝ᵥ P.col j = P j j := congrFun (congrFun hp j) j
    rw [star_dot] at hh
    exact congrArg Complex.re hh
  have he (k : I) : ‖P k j‖^2 ≤ ‖P j j‖ :=
    ((Finset.single_le_sum (f:=fun s => ‖P s j‖^2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ k)).trans_eq h).trans (Complex.re_le_norm _)
  have hj : ‖P j j‖ ≤ 1 := by nlinarith only [he j]
  nlinarith only [he i,hj]

private theorem conjugate_bound [DecidableEq I] (P A D S : Matrix I I ℂ)
    (ha : IsUnit A.det) (h : Aᴴ*A = Dᴴ*S) (hp : P*P = P)
    (hs : S*P = Pᴴ*S) (hd : P*D = D*P) (i j : I) :
    ‖(A*P*A⁻¹) i j‖ ≤ 1 := by
  let X := A*P*A⁻¹
  have hx : X*A = A*P := nonsing_inv_mul_cancel_right _ _ ha
  have ht : IsUnit Aᴴ.det := by rw [det_conjTranspose]; exact ha.star
  have he : Xᴴ*X = X := by
    apply ((isUnit_iff_isUnit_det _).mpr ha).mul_right_cancel
    apply ((isUnit_iff_isUnit_det _).mpr ht).mul_left_cancel
    calc
      _ = (A*P)ᴴ*(A*P) := by rw [←hx,conjTranspose_mul X A]; simp only [mul_assoc]
      _ = Pᴴ*(Dᴴ*S)*P := by rw [←h,conjTranspose_mul]; simp only [mul_assoc]
      _ = Dᴴ*(S*P) := by
        rw [←mul_assoc Pᴴ,←conjTranspose_mul,←hd,conjTranspose_mul,mul_assoc Dᴴ,←hs]
        simp only [mul_assoc,hp]
      _ = _ := by rw [←mul_assoc,←h,mul_assoc,hx]
  exact projection_bound X he i j

variable {r m k : ℕ} {w p : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ} {B : Mat r}
local notation "W" => Word r m k
local notation "q" => Q.map (algebraMap ℚ ℂ)
local notation "D" => torusOperator w a B Complex.I
local notation "ρ" => rho m k

theorem lie_normal (hB : Polarized w a Q B)
    (P : Projector (form Q) (subspace (lieSpace (rational_pointGroup w a B hB.basis))))
    {T : Mat r} (ht : IsUnit T.det)
    (he : (action T)ᴴ * action T = (action D)ᴴ * (form Q).map (algebraMap ℚ ℂ)) :
    P.val * action D = action D * P.val ∧
      ∀ i j, ‖(action T * P.val * (action T)⁻¹) i j‖ ≤ 1 := by
  let G := rational_pointGroup w a B hB.basis
  have h := Projector.commute hB (GradingLie.rational_lie G) (GradingLie.closed_lie G)
    (grade_mem_lie _ _ _ hB.basis) P Complex.I Complex.I_ne_zero
  rw [←action_torusOperator w a hB.basis Complex.I_ne_zero] at h
  have hp : P.valᴴ = P.val.transpose := by
    ext i j
    obtain ⟨t,ht'⟩ := rational_of_fixed (fun σ => congrFun (congrFun (P.rational σ) j) i)
    simp [conjTranspose_apply,←ht']
  exact ⟨h.eq,conjugate_bound _ _ _ _ (isUnit_iff_ne_zero.mpr (action_det_ne ht.ne_zero))
    he P.square (by rw [hp];exact P.adj) h.eq⟩

theorem vector_normal (hB : Polarized w a Q B)
    {v : W → ℂ} (hv : v ∈ hodgeVectors w a B m k p) (hn : v ≠ 0)
    {T : Mat r} (ht : IsUnit T.det) (he : Tᴴ*T = (q).transpose*D) :
    ∃ (l : ℂ) (z : W → ℂ),
      let u := (ρ T).mulVec (l • v)
      z ⬝ᵥ (l • v) = 1 ∧ (ρ D).transpose.mulVec z = z ∧
        (ρ T).transpose.mulVec (star u) = z ∧ ∀ i, ‖u i‖ ≤ 1 := by
  have hn' : (ρ T).mulVec v ≠ 0 := by
    intro h
    apply hn
    apply mulVec_injective_of_isUnit (rho_isUnit _ _ ((isUnit_iff_isUnit_det _).mpr ht))
    rwa [mulVec_zero]
  obtain ⟨l,hl⟩ := normalize _ hn'
  let u := (ρ T).mulVec ((l:ℂ) • v)
  let z := (l:ℂ) • (ρ q).transpose.mulVec v
  have hh : star u ⬝ᵥ u = 1 := by simpa only [u,mulVec_smul] using hl
  have hz : (ρ T).transpose.mulVec (star u) = z := by
    unfold u z
    rw [mulVec_smul,star_smul,mulVec_smul,(tensor_frame hB hv he).1]
    simp
  refine ⟨l,z,?_,?_,hz,unit_bound _ hh⟩
  · rw [←hz,dotProduct_comm,dotProduct_transpose_mulVec]
    exact hh
  unfold z
  rw [mulVec_smul,covector_fixed hB hv]

end
end ZilberPink.Coordinates.Intrinsic
