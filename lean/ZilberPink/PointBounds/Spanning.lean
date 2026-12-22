import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.ToLin
import ZilberPink.PointBounds.Lattice

/-!
# The integral image of a scaled projector

Take a basis of the image over the integers. If the projector is
self-adjoint for a nondegenerate integral form, its image Gram
matrix has determinant dividing a known power. No control on
the entries of the basis in the original marking is required.
-/

namespace ZilberPink

open Matrix Module
noncomputable section
variable {m : Type*} [Fintype m] [DecidableEq m] {n : ℕ}

/-- A factorization through the integral image lattice. -/
theorem integral_factor (K : Matrix m m ℤ) (d : ℤ) (hK : K * K = d • K) :
    ∃ n ≤ Fintype.card m, ∃ (V : Matrix m (Fin n) ℤ) (W : Matrix (Fin n) m ℤ),
      V * W = K ∧ W * V = d • 1 := by
  let R := K.mulVecLin.range
  obtain ⟨n, b⟩ := Submodule.basisOfPid (Pi.basisFun ℤ m) R
  let e := b.equivFun
  let v := R.subtype.comp e.symm.toLinearMap
  let w := e.toLinearMap.comp K.mulVecLin.rangeRestrict
  have hi : Function.Injective v := Subtype.val_injective.comp e.symm.injective
  have hn : n ≤ Fintype.card m := by
    simpa only [finrank_eq_card_basis (Pi.basisFun ℤ (Fin n)),
      finrank_eq_card_basis (Pi.basisFun ℤ m), Fintype.card_fin]
      using LinearMap.finrank_le_finrank_of_injective hi
  have he (a : m → ℤ) : v (w a) = K.mulVec a := by
    change (e.symm (e (K.mulVecLin.rangeRestrict a))).val = _
    rw [e.symm_apply_apply]
    rfl
  let V := LinearMap.toMatrix' v
  let W := LinearMap.toMatrix' w
  refine ⟨n, hn, V, W, ?_, ?_⟩
  · apply Matrix.ext_iff_mulVec.mpr
    intro a
    simp only [←mulVec_mulVec, V, W, LinearMap.toMatrix'_mulVec, he]
  apply Matrix.ext_iff_mulVec.mpr
  intro a
  simp only [←mulVec_mulVec, V, W, LinearMap.toMatrix'_mulVec, smul_mulVec, one_mulVec]
  apply hi
  rw [he, map_smul]
  obtain ⟨z, hz⟩ := (e.symm a).property
  change K.mulVec z = v a at hz
  rw [←hz, mulVec_mulVec, hK, smul_mulVec]

/-- The adjugate yields an integral multiple of the inverse Gram matrix. -/
theorem integral_gram_inverse (K R : Matrix m m ℤ) (d : ℤ)
    (V : Matrix m (Fin n) ℤ) (W : Matrix (Fin n) m ℤ)
    (h : V * W = K) (h' : W * V = d • 1) (hadj : Kᵀ * R = R * K) :
    (Vᵀ * R * V) * (W * R.adjugate * Wᵀ) = (d^2 * R.det) • 1 := by
  have hv : K * V = d • V := by rw [←h, Matrix.mul_assoc, h', Matrix.mul_smul, Matrix.mul_one]
  calc
    _ = Vᵀ * (R * (V * W)) * R.adjugate * Wᵀ := by simp only [Matrix.mul_assoc]
    _ = (K * V)ᵀ * (R * R.adjugate) * Wᵀ := by
      rw [h, ←hadj, transpose_mul]
      simp only [Matrix.mul_assoc]
    _ = _ := by
      rw [hv, transpose_smul, mul_adjugate, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
        Matrix.smul_mul, ←transpose_mul, h', transpose_smul, transpose_one, smul_smul, smul_smul]
      congr 1
      ring

/-- Absolute discriminant bound for the induced form. -/
theorem integral_gram_det (K R : Matrix m m ℤ) (d : ℤ)
    (V : Matrix m (Fin n) ℤ) (W : Matrix (Fin n) m ℤ)
    (h : V * W = K) (h' : W * V = d • 1) (hadj : Kᵀ * R = R * K) (hd : d ≠ 0) (hr : R.det ≠ 0) :
    (Vᵀ * R * V).det ≠ 0 ∧ |(Vᵀ * R * V).det| ≤ (d^2 * |R.det|)^n := by
  have he := congrArg Matrix.det (integral_gram_inverse K R d V W h h' hadj)
  rw [det_mul, det_smul, Fintype.card_fin, det_one, mul_one] at he
  have hn : (Vᵀ * R * V).det * (W * R.adjugate * Wᵀ).det ≠ 0 := by
    rw [he]
    exact pow_ne_zero _ (mul_ne_zero (pow_ne_zero _ hd) hr)
  refine ⟨left_ne_zero_of_mul hn, ?_⟩
  calc
    _ ≤ |(Vᵀ * R * V).det| * |(W * R.adjugate * Wᵀ).det| :=
      le_mul_of_one_le_right (abs_nonneg _) (Int.one_le_abs (right_ne_zero_of_mul hn))
    _ = _ := by rw [←abs_mul, he, abs_pow, abs_mul, abs_of_nonneg (sq_nonneg d)]

end
end ZilberPink

namespace ZilberPink.ShortBasis
open Matrix Set
noncomputable section
variable {n l : ℕ} {ι κ : Type}

private theorem height_scale (b r : ℤ) (hb : b ≠ 0) (hn : n ≤ l)
    {t : ℤ} (ht : |t| ≤ (b^2 * |r|)^n) :
    (1+|(t:ℝ)|)^2 ≤ ((1+(1+r.natAbs)^l)^2 * b.natAbs^(4*l):ℕ) := by
  have h : t.natAbs ≤ (b.natAbs^2*r.natAbs)^n := by
    have : (t.natAbs:ℤ) ≤ ↑((b.natAbs^2*r.natAbs)^n) := by
      simpa using ht
    exact_mod_cast this
  have hp := Int.natAbs_pos.mpr hb
  have hh : 1 + t.natAbs ≤ (1+(1+r.natAbs)^l) * (b.natAbs^2)^l := by
    calc
      _ ≤ (b.natAbs^2)^l + (b.natAbs^2 * (1+r.natAbs))^l := by
        have h₁ : 0 < (b.natAbs^2)^l := by positivity
        have h₂ : 0 < b.natAbs^2 * (1+r.natAbs) := by positivity
        refine Nat.add_le_add h₁ (h.trans ?_)
        apply le_trans (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (Nat.le_add_left _ _)) n)
        exact pow_le_pow_right₀ (show 1 ≤ _ from h₂) hn
      _ = _ := by rw [mul_pow];ring
  have hh' : (1+t.natAbs)^2 ≤ (1+(1+r.natAbs)^l)^2 * b.natAbs^(4*l) := by
    calc
      _ ≤ ((1+(1+r.natAbs)^l) * (b.natAbs^2)^l)^2 := Nat.pow_le_pow_left hh _
      _ = _ := by rw [mul_pow,← pow_mul, ← pow_mul, show 2*(l*2) = 4*l by omega]
  have he : (t.natAbs:ℝ) = |(t:ℝ)| := by rw [←Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]
  rw [←he];exact_mod_cast hh'

theorem coeff_span (l : ℕ) (r : ℤ) :
    ∃ C : ℕ, ∀ n ≤ l, ∀ G : Gram n, (realMat G).PosDef →
      ∀ b : ℤ, b ≠ 0 → |G.det| ≤ (b^2*|r|)^n →
      Submodule.span ℂ (cx '' {z | (quad G z : ℝ) ≤ (C*b.natAbs^(4*l):ℕ)}) = ⊤ := by
  choose C hC h using bounded_basis
  choose D hD using (fun n => exists_nat_ge (C n))
  let a := ∑ n ∈ Finset.range (l+1), D n
  let e := (1+(1+r.natAbs)^l)^2
  refine ⟨a*e,fun n hn G hp b hb ht => complex_span _ ?_⟩
  have ha : D n ≤ a := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
  apply top_unique
  rw [←h n G hp]
  apply Submodule.span_mono
  rintro x ⟨z,rfl,hz⟩
  refine ⟨z,?_,rfl⟩
  change (quad G z : ℝ) ≤ _
  rw [mul_assoc,Nat.cast_mul]
  exact hz.trans (mul_le_mul ((hD n).trans (Nat.cast_le.mpr ha))
    (height_scale b r hb hn ht) (sq_nonneg _) (Nat.cast_nonneg _))

lemma cm_inj {V W : Matrix ι κ ℤ} (h : cm V = cm W) : V = W := by
  ext i j
  have : (V i j:ℂ) = W i j := congrArg (fun A => A i j) h
  exact_mod_cast this

lemma cm_smul (d : ℤ) (V : Matrix ι κ ℤ) : cm (d • V) = (d:ℂ) • cm V := by
  ext; simp [cm]

lemma cm_prod {ν : Type} [Fintype κ] (V : Matrix ι κ ℤ) (W : Matrix κ ν ℤ) :
    cm (V*W) = cm V * cm W := Matrix.map_mul

theorem cleared [Fintype ι] [DecidableEq ι]
    (S K : Matrix ι ι ℂ) (hS : S.det ≠ 0) (hs : S*K = Kᴴ*S) (hk : K*K = K)
    (q : ℕ) (hq : 1 ≤ q) (R : Matrix ι ι ℤ) (hR : cm R = (q:ℂ) • S)
    (b : ℤ) (L : Matrix ι ι ℤ) (hL : cm L = (b:ℂ) • K) :
    R.det ≠ 0 ∧ L*L = b • L ∧ Lᵀ*R = R*L := by
  refine ⟨?_, ?_, ?_⟩
  · have hd : (cm R).det ≠ 0 := by
      rw [hR,det_smul]
      exact mul_ne_zero (pow_ne_zero _ (by exact_mod_cast (by omega : q ≠ 0))) hS
    intro he
    apply hd
    change ((Int.castRingHom ℂ).mapMatrix R).det = 0
    rw [←RingHom.map_det,he,map_zero]
  · apply cm_inj
    rw [cm_prod,cm_smul,hL,smul_mul_assoc,mul_smul_comm,hk]
  · apply cm_inj
    rw [cm_prod,cm_prod,cm_adj,hL,hR,conjTranspose_smul,star_intCast,
        smul_mul_assoc,mul_smul_comm,smul_mul_assoc,mul_smul_comm,hs]
    exact smul_comm _ _ _

end
end ZilberPink.ShortBasis

namespace ZilberPink.ShortBasis
open Matrix Set
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem spanning (S : Matrix ι ι ℂ) (hS : S.det ≠ 0)
    (q : ℕ) (hq : 1 ≤ q) (R : Matrix ι ι ℤ) (hR : cm R = (q:ℂ) • S) :
    ∃ C : ℕ, ∀ (H : Submodule ℂ (ι → ℂ)) (U : Matrix ι ι ℂ)
      (_ : U.det ≠ 0) (_ : ∀ x ∈ H, S *ᵥ x = (Uᴴ * U) *ᵥ x)
      (K : Matrix ι ι ℂ) (_ : S*K = Kᴴ*S) (_ : ∀ x, K *ᵥ x ∈ H)
      (_ : ∀ x ∈ H, K *ᵥ x = x) (b : ℤ) (_ : b ≠ 0)
      (L : Matrix ι ι ℤ) (_ : cm L = (b:ℂ) • K),
      H ≤ Submodule.span ℂ {x | ∃ z : ι → ℤ, cx z = x ∧ x ∈ H ∧
        (star x ⬝ᵥ (S *ᵥ x)).re ≤ (C*b.natAbs^(4*Fintype.card ι):ℕ)} := by
  obtain ⟨C,hC⟩ := coeff_span (Fintype.card ι) R.det
  refine ⟨C,?_⟩
  intro H U hU hu K hK hk hk' b hb L hL
  have hh : K*K = K := ext_iff_mulVec.mpr (fun x => by rw [←mulVec_mulVec,hk' _ (hk x)])
  obtain ⟨hr,hl,ha⟩ := cleared S K hS hK hh q hq R hR b L hL
  obtain ⟨n,hn,V,W,hv,hw⟩ := integral_factor L b hl
  have hc : (b:ℂ) ≠ 0 := by exact_mod_cast hb
  have hv' : cm V * cm W = (b:ℂ) • K := by rw [←cm_prod,hv,hL]
  have hw' : cm W * cm V = (b:ℂ) • 1 := by rw [←cm_prod,hw,cm_smul];simp [cm]
  let T := U * cm V
  have hi : Function.Injective T.mulVec := by
    intro x y he
    simp only [T,←mulVec_mulVec] at he
    have he' := congrArg (cm W).mulVec
      (Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det U).mpr
        (isUnit_iff_ne_zero.mpr hU)) he)
    rw [mulVec_mulVec,mulVec_mulVec,hw',smul_mulVec,smul_mulVec,one_mulVec,one_mulVec] at he'
    exact smul_right_injective _ hc he'
  have hm (x : Fin n → ℂ) : cm V *ᵥ x ∈ H := by
    have he : (b:ℂ) • (K *ᵥ (cm V *ᵥ x)) = (b:ℂ) • (cm V *ᵥ x) := by
      rw [←smul_mulVec,←hv',mulVec_mulVec,Matrix.mul_assoc,hw',Matrix.mul_smul,Matrix.mul_one,smul_mulVec]
    rw [← smul_right_injective _ hc he]
    exact hk _
  have hs : S * cm V = (Uᴴ * U) * cm V := by
    apply ext_iff_mulVec.mpr
    intro x
    rw [←mulVec_mulVec,hu _ (hm x),mulVec_mulVec]
  let G := Vᵀ * R * V
  have hg : cm G = (q:ℂ) • ((cm V)ᴴ * (S * cm V)) := by
    rw [show G = Vᵀ * R * V from rfl,cm_prod,cm_prod,cm_adj,Matrix.mul_assoc,hR,
      Matrix.smul_mul,Matrix.mul_smul]
  have hp : (realMat G).PosDef := positive G T q hq hi (by
    rw [hg,hs,show T = U * cm V from rfl,conjTranspose_mul]
    simp only [Matrix.mul_assoc])
  have hd := (integral_gram_det L R b V W hv hw ha hb hr).2
  let D := C*b.natAbs^(4*Fintype.card ι)
  let P : Set (Fin n → ℤ) := {z | (quad G z : ℝ) ≤ D}
  let J := Submodule.span ℂ {x | ∃ z : ι → ℤ, cx z = x ∧ x ∈ H ∧
        (star x ⬝ᵥ (S *ᵥ x)).re ≤ D}
  have he (z : Fin n → ℤ) : (quad G z : ℝ) =
      (q:ℝ)*(star (cm V *ᵥ cx z) ⬝ᵥ (S *ᵥ (cm V *ᵥ cx z))).re := by
    have ht : (quad G z : ℂ) = star (cx z) ⬝ᵥ (cm G *ᵥ cx z) := by
      simp [cx,quad,dotProduct,mulVec,cm]
    rw [hg,smul_mulVec,dotProduct_smul,smul_eq_mul,←mulVec_mulVec,
      dotProduct_mulVec,←star_mulVec,←mulVec_mulVec] at ht
    simpa using congrArg Complex.re ht
  have hm' : ∀ x, cm V *ᵥ x ∈ J := by
    have heq : Submodule.span ℂ (cx '' P) = ⊤ := hC n hn G hp b hb hd
    have hl : Submodule.span ℂ (cx '' P) ≤ J.comap (cm V).mulVecLin := by
      apply Submodule.span_le.mpr
      rintro _ ⟨z,hz,rfl⟩
      change cm V *ᵥ cx z ∈ J
      apply Submodule.subset_span
      refine ⟨V *ᵥ z,(cm_vec V z).symm,hm _,?_⟩
      change (quad G z : ℝ) ≤ D at hz
      rw [he] at hz
      exact le_of_mul_le_mul_left (hz.trans
        (le_mul_of_one_le_left (Nat.cast_nonneg _) (by exact_mod_cast hq))) (by positivity)
    rw [heq] at hl
    exact fun x => hl (Submodule.mem_top)
  change H ≤ J
  intro x hx
  have hx' := hm' (cm W *ᵥ x)
  rw [mulVec_mulVec,hv',smul_mulVec,hk' x hx] at hx'
  exact (J.smul_mem_iff hc).mp hx'

end
end ZilberPink.ShortBasis
