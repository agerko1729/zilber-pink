import ZilberPink.Elliptic.Height
import ZilberPink.IsogenyHeightIndex
import ZilberPink.ParameterField
import ZilberPink.SchneiderCurve
import ZilberPink.SchneiderScaled

/-! # Degree and absolute height of a chosen complex root -/

namespace ZilberPink.Legendre.CM.Node

open Polynomial Precision.LineApprox

/-- Adjoining a specified nth root increases the degree by a factor
of at most n. Its absolute logarithmic height is the original height divided by n. -/
theorem root_field_height {K : IntermediateField ℚ ℂ} [NumberField K]
    (s : K) {ρ : ℂ} {n : ℕ} (hn : 0 < n) (hρ : ρ^n = (s:ℂ)) :
    ∃ (F : IntermediateField ℚ ℂ) (_ : NumberField F) (_ : K ≤ F) (hm : ρ ∈ F),
      Module.finrank ℚ F ≤ n * Module.finrank ℚ K ∧
        (n:ℝ) * absoluteHeight (⟨ρ,hm⟩ : F) = absoluteHeight s := by
  have he : (X^n - C s).eval₂ (algebraMap K ℂ) ρ = 0 := by
    rw [eval₂_sub,eval₂_pow,eval₂_X,eval₂_C,hρ]
    exact sub_self _
  obtain ⟨F,hF,hKF,hm,hd⟩ := Energy.Characters.Equation.field_of_root (monic_X_pow_sub_C s hn.ne') he
  rw [natDegree_X_pow_sub_C,mul_comm] at hd
  let x : F := ⟨ρ,hm⟩
  let f := (IntermediateField.inclusion hKF).toRingHom
  have hx : x^n = f s := Subtype.ext hρ
  refine ⟨F,hF,hKF,hm,hd,?_⟩
  rw [← absoluteHeight_map f s,← hx,absoluteHeight,absoluteHeight,Height.logHeight₁_pow,mul_div_assoc]

end ZilberPink.Legendre.CM.Node

/-!
## Weierstrass normalization and relative speed
-/

namespace ZilberPink.Schneider.Curve

open UpperHalfPlane ModularForm EisensteinSeries Legendre Legendre.CM Coordinates.UpperCharts
noncomputable section

/-- Normalization by the weight-twelve discriminant. -/
structure Normalized (D : Curve) : Prop where
  scale : D.w^12 = ((Real.pi:ℂ)^12 * Node.disc D.tau)⁻¹
  cube : D.G^3 = (4/3:ℂ)^3 * (Delta.J D.tau + 768)
  square : D.H^2 = (8/27:ℂ)^2 * (Delta.J D.tau - 960)

theorem exists_normalized {τ : ℂ} (hτ : 0 < τ.im) (hn : ¬ QuadraticSlope τ)
    (ha : IsAlgebraic ℚ (Delta.J τ)) : ∃ D : Curve, D.tau = τ ∧ D.Normalized := by
  let z : ℍ := ⟨τ,hτ⟩
  have hπ : (Real.pi:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hd := Node.disc_ne hτ
  obtain ⟨w,hw⟩ := IsAlgClosed.exists_pow_nat_eq (((Real.pi:ℂ)^12 * Node.disc τ)⁻¹) (by decide : 0 < 12)
  have hw' : w ≠ 0 := by
    intro e
    rw [e,zero_pow (by decide : 12 ≠ 0)] at hw
    exact inv_ne_zero (mul_ne_zero (pow_ne_zero _ hπ) hd) hw.symm
  obtain ⟨he,hf⟩ := eisen_quotients τ hτ
  have hG : ((normalizedPair z).g₂ * w^4)^3 = (4/3:ℂ)^3 * (Delta.J τ + 768) := by
    rw [←he,normalizedPair_g₂,mul_pow,←pow_mul w,show 4*3=12 by decide,hw]
    field_simp
    rfl
  have hH : ((normalizedPair z).g₃ * w^6)^2 = (8/27:ℂ)^2 * (Delta.J τ - 960) := by
    rw [←hf,normalizedPair_g₃,mul_pow,←pow_mul w,show 6*2=12 by decide,hw]
    field_simp
    rfl
  have hg : IsAlgebraic ℚ ((normalizedPair z).g₂ * w^4) := by
    apply IsAlgebraic.of_pow (n:=3) (by decide)
    rw [hG]
    have hc : IsAlgebraic ℚ (4/3:ℂ) := by simpa using isAlgebraic_algebraMap (A:=ℂ) (4/3:ℚ)
    exact (hc.pow _).mul (ha.add (by simpa using isAlgebraic_nat (R:=ℚ) (A:=ℂ) 768))
  have hh : IsAlgebraic ℚ ((normalizedPair z).g₃ * w^6) := by
    apply IsAlgebraic.of_pow (n:=2) (by decide)
    rw [hH]
    have hc : IsAlgebraic ℚ (8/27:ℂ) := by simpa using isAlgebraic_algebraMap (A:=ℂ) (8/27:ℚ)
    exact (hc.pow _).mul (ha.sub (by simpa using isAlgebraic_nat (R:=ℚ) (A:=ℂ) 960))
  exact ⟨⟨normalizedPair z,w,rfl,hτ,hn,hw',hg,hh⟩,rfl,hw,hG,hH⟩

/-- Speed in E's arithmetic time when D's lattice coordinate is
divided by the denominator of the fractional transformation. -/
def speed (D E : Curve) (A : MatZ) := D.w / (Legendre.CM.row A D.tau 1 * E.w)

theorem Normalized.speed_pow {D E : Curve} (hD : D.Normalized) (hE : E.Normalized)
    {A : MatZ} (hA : 0 < A.det) (he : E.tau = frac A D.tau) :
    (D.speed E A)^12 = Node.slash A D.tau := by
  have hπ : (Real.pi:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hd := Node.disc_ne (show 0 < D.tau.im from D.positive)
  have he' := Node.disc_ne (show 0 < E.tau.im from E.positive)
  have hr := row_ne hA (show 0 < D.tau.im from D.positive)
  rw [speed,div_pow,mul_pow,hD.scale,hE.scale,Node.slash,←he]
  field_simp

/-- A single nonquadraticity test suffices for both lattices. -/
theorem exists_normalized_pair {A : MatZ} {z : ℂ} (hA : 0 < A.det) (hz : 0 < z.im)
    (hn : ¬ QuadraticSlope z) (hx : IsAlgebraic ℚ (Delta.J z))
    (hy : IsAlgebraic ℚ (Delta.J (frac A z))) :
    ∃ D E : Curve, D.tau = z ∧ E.tau = frac A z ∧ D.Normalized ∧ E.Normalized ∧
      (D.speed E A)^12 = Node.slash A z := by
  have hp := frac_pos hA hz
  have hm := (frac_eq_iff_matches hA hz).mp rfl
  let n := A.det.toNat
  have he : A.det = (n:ℤ) := (Int.toNat_of_nonneg hA.le).symm
  have hr := IsogenyHeight.BoundedMatch.related hz hp (b:=n) ⟨n,by omega,le_rfl,A,he,hm⟩
  let P := (Factors.Decomposition.single (I:=Unit) hz).plus (Factors.Decomposition.single (I:=Unit) hp)
  have hv : ¬ QuadraticSlope (frac A z) := P.related_active (i:=Sum.inl ()) (j:=Sum.inr ()) hn hr.symm
  obtain ⟨D,hd,hD⟩ := exists_normalized hz hn hx
  obtain ⟨E,hf,hE⟩ := exists_normalized hp hv hy
  refine ⟨D,E,hd,hf,hD,hE,?_⟩
  rw [hD.speed_pow hE hA (by rw [hd,hf]),hd]

end
end ZilberPink.Schneider.Curve

/-!
## Number fields for a normalized Weierstrass model

The two coefficients require a cube root and a square root.
A point above one of the first four integers requires just one
more square root. We bound the absolute logarithmic heights
throughout the tower.
-/

namespace ZilberPink.Legendre.CM.Node

open Schneider Precision.LineApprox
noncomputable section

variable {K F : IntermediateField ℚ ℂ} [NumberField K] [NumberField F]

theorem absoluteHeight_inclusion (h : K ≤ F) {x : ℂ} (hx : x ∈ K) :
    absoluteHeight (⟨x,h hx⟩ : F) = absoluteHeight (⟨x,hx⟩ : K) :=
  absoluteHeight_map (IntermediateField.inclusion h).toRingHom ⟨x,hx⟩

private theorem ah_nonneg (x : K) : 0 ≤ absoluteHeight x := by
  unfold absoluteHeight
  positivity

private theorem ah_mul (x y : K) : absoluteHeight (x*y) ≤ absoluteHeight x + absoluteHeight y := by
  unfold absoluteHeight
  rw [←add_div]
  exact div_le_div_of_nonneg_right (Height.logHeight₁_mul_le x y) (Nat.cast_nonneg _)

private theorem ah_pow (x : K) (n : ℕ) : absoluteHeight (x^n) = (n:ℝ) * absoluteHeight x := by
  rw [absoluteHeight,Height.logHeight₁_pow,mul_div_assoc]
  rfl

private theorem ah_div (x y : K) : absoluteHeight (x/y) ≤ absoluteHeight x + absoluteHeight y := by
  simpa only [div_eq_mul_inv,absoluteHeight,Height.logHeight₁_inv] using ah_mul x y⁻¹

private theorem ah_add (x y : K) : absoluteHeight (x+y) ≤ 1 + absoluteHeight x + absoluteHeight y := by
  have hp : (0:ℝ) < Module.finrank ℚ K := by exact_mod_cast Module.finrank_pos (R:=ℚ) (M:=K)
  have h := div_le_div_of_nonneg_right (Height.logHeight₁_add_le x y) hp.le
  rw [NumberField.totalWeight_eq_finrank,add_div,add_div,mul_div_cancel_left₀ _ hp.ne'] at h
  have ht := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)
  unfold absoluteHeight
  linarith only [h,ht]

private theorem ah_sub (x y : K) : absoluteHeight (x-y) ≤ 1 + absoluteHeight x + absoluteHeight y := by
  simpa only [sub_eq_add_neg,absoluteHeight,Height.logHeight₁_neg] using ah_add x (-y)

private theorem ah_small (n : ℕ) (hn : n ≤ 1024) : absoluteHeight (n:K) ≤ 10 := by
  by_cases hz : n = 0
  · simp [hz,absoluteHeight]
  letI : NeZero n := ⟨hz⟩
  have h := absoluteHeight_map (algebraMap ℚ K) (n:ℚ)
  rw [map_natCast] at h
  rw [h,absoluteHeight,Rat.logHeight₁_natCast,Module.finrank_self,Nat.cast_one,div_one]
  have hp : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hz
  have he : (n:ℝ) ≤ 2^10 := by norm_num; exact_mod_cast hn
  have ht := Real.log_le_log hp he
  rw [Real.log_pow,Nat.cast_ofNat] at ht
  have h₂ := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)
  linarith only [ht,h₂]

variable (x : K) (D : Curve)
    (hG : D.G^3 = (4/3:ℂ)^3 * ((x:ℂ)+768))
    (hH : D.H^2 = (8/27:ℂ)^2 * ((x:ℂ)-960))

include hG hH in
/-- The coefficients can be adjoined with relative degree at most six. -/
theorem normalized_field :
    ∃ (F : IntermediateField ℚ ℂ) (_ : NumberField F) (_ : K ≤ F) (hg : D.G ∈ F) (hh : D.H ∈ F),
      Module.finrank ℚ F ≤ 6 * Module.finrank ℚ K ∧
        absoluteHeight (⟨D.G,hg⟩ : F) ≤ absoluteHeight x + 32 ∧
        absoluteHeight (⟨D.H,hh⟩ : F) ≤ absoluteHeight x + 32 := by
  let a : K := (4/3)^3 * (x+768)
  let b : K := (8/27)^2 * (x-960)
  have ha : D.G^3 = (a:ℂ) := by
    change D.G^3 = algebraMap K ℂ ((4/3)^3 * (x+768))
    rw [map_mul,map_pow,map_div₀,map_add,map_ofNat,map_ofNat,map_ofNat]
    exact hG
  have hb : D.H^2 = (b:ℂ) := by
    change D.H^2 = algebraMap K ℂ ((8/27)^2 * (x-960))
    rw [map_mul,map_pow,map_div₀,map_sub,map_ofNat,map_ofNat,map_ofNat]
    exact hH
  obtain ⟨E,hE,hKE,hg,de,eg⟩ := root_field_height a (by decide) ha
  let f := (IntermediateField.inclusion hKE).toRingHom
  obtain ⟨F,hF,hEF,hh,df,eh⟩ := root_field_height (f b) (by decide) hb
  rw [absoluteHeight_map f] at eh
  refine ⟨F,hF,hKE.trans hEF,hEF hg,hh,by omega,?_,?_⟩
  · rw [absoluteHeight_inclusion hEF hg]
    have h := ah_mul ((4/3:K)^3) (x+768)
    rw [ah_pow,Nat.cast_ofNat] at h
    have h₄ : absoluteHeight (4:K) ≤ 10 := ah_small 4 (by decide)
    have h₃ : absoluteHeight (3:K) ≤ 10 := ah_small 3 (by decide)
    have h₇ : absoluteHeight (768:K) ≤ 10 := ah_small 768 (by decide)
    simp only [a,Nat.cast_ofNat] at eg
    linarith only [eg,h,ah_div (4:K) 3,ah_add x 768,h₄,h₃,h₇,ah_nonneg x]
  have h := ah_mul ((8/27:K)^2) (x-960)
  rw [ah_pow,Nat.cast_ofNat] at h
  have h₈ : absoluteHeight (8:K) ≤ 10 := ah_small 8 (by decide)
  have h₂ : absoluteHeight (27:K) ≤ 10 := ah_small 27 (by decide)
  have h₉ : absoluteHeight (960:K) ≤ 10 := ah_small 960 (by decide)
  simp only [b,Nat.cast_ofNat] at eh
  linarith only [eh,h,ah_div (8:K) 27,ah_sub x 960,h₈,h₂,h₉,ah_nonneg x]

include hG hH in
/-- One further quadratic extension contains the ordinate. -/
theorem normalized_point_field {u : ℂ} (hu : u ∉ D.L.lattice)
    (hx : D.xFn u ∈ ({0,1,2,3} : Set ℂ)) :
    ∃ (F : IntermediateField ℚ ℂ) (_ : NumberField F) (_ : K ≤ F)
      (hg : D.G ∈ F) (hh : D.H ∈ F) (hy : D.yFn u ∈ F),
      Module.finrank ℚ F ≤ 12 * Module.finrank ℚ K ∧
        absoluteHeight (⟨D.G,hg⟩ : F) ≤ absoluteHeight x + 32 ∧
        absoluteHeight (⟨D.H,hh⟩ : F) ≤ absoluteHeight x + 32 ∧
        absoluteHeight (⟨D.yFn u,hy⟩ : F) ≤ absoluteHeight x + 64 := by
  obtain ⟨n,hn,hval⟩ : ∃ n : ℕ, n ≤ 3 ∧ D.xFn u = (n:ℂ) := by
    rcases hx with h | h | h | h
    · exact ⟨0,by decide,by simpa using h⟩
    · exact ⟨1,by decide,by simpa using h⟩
    · exact ⟨2,by decide,h⟩
    exact ⟨3,by decide,h⟩
  obtain ⟨E,hE,hKE,hg,hh,de,eg,eh⟩ := normalized_field x D hG hH
  let g : E := ⟨D.G,hg⟩
  let b : E := ⟨D.H,hh⟩
  let c : E := 4 * (n:E)^3
  let s := c - g * (n:E) - b
  have hs : D.yFn u^2 = (s:ℂ) := by
    rw [D.cubic_eval hu,hval,Curve.cubic]
    simp only [Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,Polynomial.eval_X]
    change _ = algebraMap E ℂ (4 * (n:E)^3 - g * (n:E) - b)
    simp only [map_sub,map_mul,map_pow,map_ofNat,map_natCast]
    rfl
  obtain ⟨F,hF,hEF,hy,df,ey⟩ := root_field_height s (by decide) hs
  refine ⟨F,hF,hKE.trans hEF,hEF hg,hEF hh,hy,by omega,
    (absoluteHeight_inclusion hEF hg).trans_le eg,(absoluteHeight_inclusion hEF hh).trans_le eh,?_⟩
  have hc : absoluteHeight c ≤ 10 := by
    have h : 4 * n^3 ≤ 1024 := (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hn 3)).trans (by decide)
    simpa only [c,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using ah_small (K:=E) _ h
  have hn' := ah_small (K:=E) n (by omega)
  change absoluteHeight g ≤ _ at eg
  change absoluteHeight b ≤ _ at eh
  simp only [s,Nat.cast_ofNat] at ey
  linarith only [ey,eg,eh,hc,hn',ah_sub (c-g*(n:E)) b,ah_sub c (g*(n:E)),ah_mul g (n:E)]

end
end ZilberPink.Legendre.CM.Node

/-!
## An arithmetic normalization of two isogenous lattices

For non-CM periods related by an integral matrix of positive determinant,
the scalar comparing the rescaled invariant differentials has degree at
most twelve over the field of the two modular invariants. Its absolute
logarithmic height grows at most logarithmically with the determinant.
-/

namespace ZilberPink.Schneider.Curve

open Legendre Legendre.CM Precision.LineApprox
noncomputable section

/-- The only arithmetic assumptions are on the two endpoint invariants. -/
theorem arithmetic_speed :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (K : IntermediateField ℚ ℂ) [NumberField K] (x y : K)
      (N : ℕ) (A : MatZ) (z : ℂ), 0 < N → A.det = N → 0 < z.im →
      ¬ Coordinates.UpperCharts.QuadraticSlope z →
      (x:ℂ) = Delta.J z → (y:ℂ) = Delta.J (frac A z) →
      ∃ D E : Curve, D.tau = z ∧ E.tau = frac A z ∧ D.Normalized ∧ E.Normalized ∧
        ∃ (F : IntermediateField ℚ ℂ) (_ : NumberField F) (_ : K ≤ F) (ρ : F),
          Module.finrank ℚ F ≤ 12 * Module.finrank ℚ K ∧
          (ρ:ℂ) = D.speed E A ∧ ρ ≠ 0 ∧
          12 * absoluteHeight ρ ≤ absoluteHeight y + 6 * Real.log N + C := by
  obtain ⟨C,hC,h⟩ := Node.slash_height
  refine ⟨C,hC,?_⟩
  intro K _ x y N A z hN hA hz hn hx hy
  have hp : 0 < A.det := by rw [hA]; exact_mod_cast hN
  have ha (t : K) : IsAlgebraic ℚ (t:ℂ) :=
    (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) t).algHom K.val
  obtain ⟨D,E,hd,he,d,e,hp'⟩ := exists_normalized_pair hp hz hn (hx ▸ ha x) (hy ▸ ha y)
  obtain ⟨s,hs,_,hb⟩ := h K x y N A z hN hA hz hn hx hy
  obtain ⟨F,hF,hKF,hm,hdeg,hheight⟩ :=
    Node.root_field_height s (by decide : 0 < 12) (hp'.trans hs.symm)
  refine ⟨D,E,hd,he,d,e,F,hF,hKF,⟨_,hm⟩,hdeg,rfl,?_,hheight.le.trans hb⟩
  intro hzero
  have hv : D.speed E A = 0 := congrArg Subtype.val hzero
  rw [speed,hd] at hv
  exact div_ne_zero D.hw (mul_ne_zero (row_ne hp hz) E.hw) hv

end
end ZilberPink.Schneider.Curve

/-!
## A common number field for two marked Weierstrass curves

We adjoin the coefficients and marked coordinates of each curve
before adjoining the relative speed. Each of the three steps
increases the degree by a factor of at most twelve.
-/

namespace ZilberPink.Schneider.Curve

open Legendre Legendre.CM Precision.LineApprox
noncomputable section

private theorem abscissa (F : IntermediateField ℚ ℂ) [NumberField F] {z : ℂ}
    (hz : z ∈ ({0,1,2,3} : Set ℂ)) : ∃ t : F, (t:ℂ) = z ∧ absoluteHeight t ≤ 3 := by
  have h (n : ℕ) (hn : n ≤ 3) : absoluteHeight (n:F) ≤ 3 := by
    have hd : (0:ℝ) < Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos (R:=ℚ) (M:=F)
    rw [absoluteHeight,div_le_iff₀ hd]
    have hl : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
    refine (Precision.HeightLE.natCast (K:=F) n).trans ((mul_le_of_le_one_right (by positivity) hl).trans ?_)
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hn) hd.le
  rcases hz with h₀ | h₁ | h₂ | h₃
  · exact ⟨0,h₀.symm,by simpa using h 0 (by decide)⟩
  · exact ⟨1,h₁.symm,by simpa using h 1 (by decide)⟩
  · exact ⟨2,h₂.symm,h 2 (by decide)⟩
  exact ⟨3,h₃.symm,h 3 (by decide)⟩

/-- The models and marks can be prescribed. The constant is absolute. -/
theorem joint_arithmetic_model :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (K : IntermediateField ℚ ℂ) [NumberField K] (x y : K)
      (D E : Curve) (u v : ℂ) (N : ℕ) (A : MatZ), D.Normalized → E.Normalized →
      (x:ℂ) = Delta.J D.tau → (y:ℂ) = Delta.J E.tau →
      u ∉ D.L.lattice → v ∉ E.L.lattice →
      D.xFn u ∈ ({0,1,2,3} : Set ℂ) → E.xFn v ∈ ({0,1,2,3} : Set ℂ) →
      0 < N → A.det = N → E.tau = frac A D.tau →
      ∃ (F : IntermediateField ℚ ℂ) (_ : NumberField F), K ≤ F ∧
        Module.finrank ℚ F ≤ 1728 * Module.finrank ℚ K ∧
        ∀ z ∈ ({D.G,E.G,D.yFn u,E.yFn v,D.speed E A,D.H,E.H,D.xFn u,E.xFn v} : Set ℂ),
          ∃ t : F, (t:ℂ) = z ∧ absoluteHeight t ≤ absoluteHeight x + absoluteHeight y + Real.log N + C := by
  obtain ⟨C,hC,h⟩ := Node.slash_height
  refine ⟨C+64,by linarith,?_⟩
  intro K _ x y D E u v N A hD hE hx hy hu hv hdu hev hN hA ht
  have hp : 0 < A.det := hA.symm ▸ Nat.cast_pos.mpr hN
  obtain ⟨s,hs,_,hs'⟩ := h K x y N A D.tau hN hA D.positive D.nonCM hx (ht ▸ hy)
  obtain ⟨L,hL,hKL,hg,hh,hi,dl,hg',hh',hi'⟩ := Node.normalized_point_field x D
    (by rw [hx]; exact hD.cube) (by rw [hx]; exact hD.square) hu hdu
  let f := (IntermediateField.inclusion hKL).toRingHom
  have hy' : (f y:ℂ) = Delta.J E.tau := hy
  obtain ⟨M,hM,hLM,hj,hk,hl,dm,hj',hk',hl'⟩ := Node.normalized_point_field (f y) E
    (by rw [hy']; exact hE.cube) (by rw [hy']; exact hE.square) hv hev
  rw [absoluteHeight_map f y] at hj' hk' hl'
  let g := (IntermediateField.inclusion (hKL.trans hLM)).toRingHom
  have hr : (D.speed E A)^12 = (g s:ℂ) := (hD.speed_pow hE hp ht).trans hs.symm
  obtain ⟨F,hF,hMF,hm,df,hm'⟩ := Node.root_field_height (g s) (by decide) hr
  rw [absoluteHeight_map g s,Nat.cast_ofNat] at hm'
  let B := absoluteHeight x + absoluteHeight y + Real.log N + (C+64)
  have hx₀ : 0 ≤ absoluteHeight x := by unfold absoluteHeight; positivity
  have hy₀ : 0 ≤ absoluteHeight y := by unfold absoluteHeight; positivity
  have hn₀ : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN)
  have hb : 64 ≤ B := by unfold B; linarith only [hC,hx₀,hy₀,hn₀]
  have hb₁ : absoluteHeight x + 64 ≤ B := by unfold B; linarith only [hC,hy₀,hn₀]
  have hb₂ : absoluteHeight y + 64 ≤ B := by unfold B; linarith only [hC,hx₀,hn₀]
  have hb₃ : absoluteHeight (⟨D.speed E A,hm⟩ : F) ≤ B := by
    unfold B
    linarith only [hm',hs',hx₀,hy₀,hn₀,hC]
  have lift {T : IntermediateField ℚ ℂ} [NumberField T] (htf : T ≤ F) {z : ℂ} (hz : z ∈ T)
      (hh : absoluteHeight (⟨z,hz⟩ : T) ≤ B) : ∃ t : F, (t:ℂ) = z ∧ absoluteHeight t ≤ B :=
    ⟨⟨z,htf hz⟩,rfl,(Node.absoluteHeight_inclusion htf hz).trans_le hh⟩
  have hLF := hLM.trans hMF
  refine ⟨F,hF,hKL.trans hLF,by omega,?_⟩
  rintro z (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
  · exact lift hLF hg (by linarith only [hg',hb₁])
  · exact lift hMF hj (by linarith only [hj',hb₂])
  · exact lift hLF hi (hi'.trans hb₁)
  · exact lift hMF hl (hl'.trans hb₂)
  · exact ⟨⟨_,hm⟩,rfl,hb₃⟩
  · exact lift hLF hh (by linarith only [hh',hb₁])
  · exact lift hMF hk (by linarith only [hk',hb₂])
  · obtain ⟨a,ha,ha'⟩ := abscissa F hdu
    exact ⟨a,ha,ha'.trans ((by norm_num : (3:ℝ) ≤ 64).trans hb)⟩
  obtain ⟨a,ha,ha'⟩ := abscissa F hev
  exact ⟨a,ha,ha'.trans ((by norm_num : (3:ℝ) ≤ 64).trans hb)⟩

end
end ZilberPink.Schneider.Curve
