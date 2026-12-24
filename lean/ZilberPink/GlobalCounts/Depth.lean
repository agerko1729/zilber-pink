import ZilberPink.CompactCounts.Interpolation

/-!
# Logarithmic depth modulo variation in a common parameter

Pass from log norms to a rational vector space by discarding functions
of the common parameter and errors of order `log H`. A polynomial whose
root has depth outside a given subspace must have a coefficient with
depth outside that subspace. Compare the two largest terms at the root.
-/

namespace ZilberPink.Coordinates.HorizontalDimension

noncomputable section

private theorem two_terms {m : ℕ} (f : Fin m → ℂ) (h : ∑ j, f j = 0)
    (hpos : ∃ j, 0 < ‖f j‖) :
    ∃ j k, j ≠ k ∧ 0 < ‖f k‖ ∧ ‖f k‖ ≤ ‖f j‖ ∧ ‖f j‖ ≤ (m:ℝ)*‖f k‖ := by
  obtain ⟨i,hi⟩ := hpos
  obtain ⟨j,_,hj⟩ := Finset.univ.exists_max_image (fun i => ‖f i‖) ⟨i, Finset.mem_univ _⟩
  have hp := hi.trans_le (hj i (Finset.mem_univ i))
  let S := Finset.univ.erase j
  have he : ∑ k ∈ S, f k = - f j := by
    apply eq_neg_of_add_eq_zero_left
    exact (Finset.sum_erase_add _ f (Finset.mem_univ j)).trans h
  have hs : S.Nonempty := by
    by_contra hn
    rw [Finset.not_nonempty_iff_eq_empty.mp hn,Finset.sum_empty] at he
    exact hp.ne' (by rw [neg_eq_zero.mp he.symm,norm_zero])
  obtain ⟨k,hk,hm⟩ := S.exists_max_image (fun i => ‖f i‖) hs
  have hb : ‖f j‖ ≤ (m:ℝ)*‖f k‖ := calc
    _ = ‖∑ i ∈ S, f i‖ := by rw [he,norm_neg]
    _ ≤ ∑ i ∈ S, ‖f i‖ := norm_sum_le _ _
    _ ≤ (S.card:ℝ)*‖f k‖ := by simpa only [nsmul_eq_mul] using Finset.sum_le_card_nsmul S _ _ hm
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast (show S.card ≤ m by simpa using Finset.card_le_univ S)) (norm_nonneg _)
  exact ⟨j,k,(Finset.mem_erase.mp hk).1.symm,
    pos_of_mul_pos_right (hp.trans_le hb) (Nat.cast_nonneg _), hj k (Finset.mem_univ _), hb⟩

/-- Two active powers balance on a logarithmic scale. The centers
depend only on the scales `σ` and the two exponents. -/
theorem log_balance {m : ℕ} {σ : Fin m → ℝ} {g : Fin m → ℂ} {t : ℂ} {H : ℝ}
    (ht : t ≠ 0) (hσ : ∀ j, 0 ≤ σ j) (hpos : ∃ j, 0 < σ j)
    (he : ∑ j, (σ j : ℂ) * g j * t^j.val = 0)
    (hg : ∀ j, 0 < σ j → 1/H ≤ ‖g j‖ ∧ ‖g j‖ ≤ H) (hm : (m:ℝ) ≤ H) (hH : 1 ≤ H) :
    ∃ j k, j ≠ k ∧ 0 < σ j ∧ 0 < σ k ∧
      |Real.log ‖t‖ - (Real.log (σ j) - Real.log (σ k)) / ((k.val:ℝ) - (j.val:ℝ))| ≤ 3 * Real.log H := by
  let f := fun j => (σ j : ℂ) * g j * t^j.val
  have hH' := zero_lt_one.trans_le hH
  have ht' := norm_pos_iff.mpr ht
  have hn (j) : ‖f j‖ = σ j * ‖g j‖ * ‖t‖ ^ j.val := by
    simp only [f,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hσ j)]
  have hne : ∃ j, 0 < ‖f j‖ := by
    obtain ⟨j,hj⟩ := hpos
    refine ⟨j,?_⟩
    rw [hn]
    exact mul_pos (mul_pos hj ((one_div_pos.mpr hH').trans_le (hg j hj).1)) (pow_pos ht' _)
  obtain ⟨j,k,hjk,hk,hkj,hjk'⟩ := two_terms f he hne
  have hj := hk.trans_le hkj
  have hscale (i) (hi : 0 < ‖f i‖) : 0 < σ i := by
    by_contra! hb
    rw [hn,le_antisymm hb (hσ i),zero_mul,zero_mul] at hi
    exact hi.false
  have heq (i) (hi : 0 < ‖f i‖) :
      |Real.log ‖f i‖ - (Real.log (σ i) + i.val*Real.log ‖t‖)| ≤ Real.log H := by
    obtain ⟨h₁,h₂⟩ := hg i (hscale i hi)
    have hv := (one_div_pos.mpr hH').trans_le h₁
    rw [hn,Real.log_mul (mul_pos (hscale i hi) hv).ne' (pow_pos ht' _).ne',
      Real.log_mul (hscale i hi).ne' hv.ne',Real.log_pow]
    have hl := Real.log_le_log (one_div_pos.mpr hH') h₁
    rw [one_div,Real.log_inv] at hl
    have hu := Real.log_le_log hv h₂
    rw [abs_le]
    constructor <;> linarith
  have hl := Real.log_le_log hk hkj
  have hu := Real.log_le_log hj (hjk'.trans (mul_le_mul_of_nonneg_right hm hk.le))
  rw [Real.log_mul hH'.ne' hk.ne'] at hu
  let d := (k.val:ℝ) - (j.val:ℝ)
  have hd : 1 ≤ |d| := by
    have hh : (1:ℤ) ≤ |(k.val:ℤ) - (j.val:ℤ)| := by
      have hn' : (k.val:ℤ) - (j.val:ℤ) ≠ 0 := by omega
      have := abs_pos.mpr hn'
      omega
    unfold d
    exact_mod_cast hh
  have hd' : d ≠ 0 := abs_pos.mp (zero_lt_one.trans_le hd)
  refine ⟨j,k,hjk,hscale j hj,hscale k hk,?_⟩
  let x := Real.log ‖t‖ - (Real.log (σ j) - Real.log (σ k)) / d
  calc
    |x| ≤ |x| * |d| := le_mul_of_one_le_right (abs_nonneg _) hd
    _ = |Real.log ‖t‖ * d - (Real.log (σ j) - Real.log (σ k))| := by
      rw [←abs_mul,show x = _ - _ / d from rfl,sub_mul,div_mul_cancel₀ _ hd']
    _ ≤ _ := by
      obtain ⟨h₁,h₂⟩ := abs_le.mp (heq j hj)
      obtain ⟨h₃,h₄⟩ := abs_le.mp (heq k hk)
      rw [abs_le]
      unfold d
      constructor <;> linarith only [hl,hu,h₁,h₂,h₃,h₄]

/-- Subdivide finitely many real intervals of arbitrary location
into sets on which the depth varies by at most one. -/
theorem interval_cover {I J : Type} (E : Finset I) (u : I → ℝ) (A : Finset J) (v : J → ℝ)
    {D : ℝ} (hD : 0 ≤ D) (hc : ∀ i ∈ E, ∃ j ∈ A, |u i - v j| ≤ D) :
    ∃ F : Finset (Finset I), (∀ P ∈ F, P ⊆ E) ∧ (∀ i ∈ E, ∃ P ∈ F, i ∈ P) ∧
      (F.card : ℝ) ≤ A.card * (2*D+1) ∧ ∀ P ∈ F, ∀ i ∈ P, ∀ j ∈ P, |u i-u j| ≤ 1 := by
  classical
  let B := A ×ˢ Finset.range (⌊2*D⌋₊+1)
  let f := fun (z : J × ℕ) => E.filter fun i => (z.2:ℝ) ≤ u i - v z.1 + D ∧ u i - v z.1 + D ≤ (z.2:ℝ)+1
  refine ⟨B.image f,?_,?_,?_,?_⟩
  · rintro _ h
    obtain ⟨_,_,rfl⟩ := Finset.mem_image.mp h
    exact Finset.filter_subset _ _
  · intro i hi
    obtain ⟨j,hj,hh⟩ := hc i hi
    let t := u i - v j + D
    have h₁ : 0 ≤ t := by unfold t; linarith only [(abs_le.mp hh).1]
    have h₂ : t ≤ 2*D := by unfold t; linarith only [(abs_le.mp hh).2]
    let z := (j,⌊t⌋₊)
    have hz : z ∈ B := Finset.mem_product.mpr ⟨hj,Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono h₂))⟩
    exact ⟨f z,Finset.mem_image_of_mem f hz,Finset.mem_filter.mpr ⟨hi,Nat.floor_le h₁,(Nat.lt_floor_add_one t).le⟩⟩
  · calc
      _ ≤ (B.card:ℝ) := Nat.cast_le.mpr Finset.card_image_le
      _ = (A.card:ℝ)*((⌊2*D⌋₊:ℝ)+1) := by simp [B]
      _ ≤ _ := by gcongr;exact Nat.floor_le (by positivity)
  rintro _ h i hi j hj
  obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp h
  obtain ⟨_,hi₁,hi₂⟩ := Finset.mem_filter.mp hi
  obtain ⟨_,hj₁,hj₂⟩ := Finset.mem_filter.mp hj
  rw [abs_le]
  constructor <;> linarith only [hi₁,hi₂,hj₁,hj₂]

theorem log_interval_cover {I : Type} (E : Finset I) (u : I → ℝ) (v : ℝ)
    {C H : ℝ} (hC : 0 ≤ C) (hH : 1 ≤ H) (hc : ∀ i ∈ E, |u i - v| ≤ C * Real.log H) :
    ∃ F : Finset (Finset I), (∀ P ∈ F, P ⊆ E) ∧ (∀ i ∈ E, ∃ P ∈ F, i ∈ P) ∧
      (F.card : ℝ) ≤ (2*C+1)*H ∧ ∀ P ∈ F, ∀ i ∈ P, ∀ j ∈ P, |u i-u j| ≤ 1 := by
  obtain ⟨F,h₁,h₂,h₃,h₄⟩ := interval_cover E u {v} id (mul_nonneg hC (Real.log_nonneg hH))
    (fun i hi => ⟨v,Finset.mem_singleton_self _,hc i hi⟩)
  rw [Finset.card_singleton,Nat.cast_one,one_mul] at h₃
  have hl := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (zero_lt_one.trans_le hH)) hC
  exact ⟨F,h₁,h₂,by linarith,h₄⟩

end
end ZilberPink.Coordinates.HorizontalDimension

namespace ZilberPink.Coordinates.Depth
open Set Filter
open scoped Topology
noncomputable section
variable {I A : Type}

/-- All members of a counting test have the same parameter and height.
The radius of a strip is compared to the logarithm of this height. -/
structure Sample (I A : Type) where
  L : Ultrafilter I
  a : I → A
  r : I → ℝ
  growth : Tendsto r L atTop

namespace Sample
variable (s : Sample I A)

def strips : Submodule ℚ (I → ℝ) where
  carrier := {x | ∃ (c : A → ℝ) (M : ℝ), 0 ≤ M ∧ ∀ᶠ i in (s.L : Filter I),
    |x i - c (s.a i)| ≤ M * Real.log (s.r i)}
  zero_mem' := ⟨0,0,le_rfl,.of_forall fun _ => by simp⟩
  add_mem' := by
    rintro x y ⟨b,M,hM,hb⟩ ⟨c,N,hN,hc⟩
    refine ⟨b+c,M+N,add_nonneg hM hN,?_⟩
    filter_upwards [hb,hc] with i hb hc
    simp only [Pi.add_apply,add_sub_add_comm,add_mul]
    exact (abs_add_le _ _).trans (add_le_add hb hc)
  smul_mem' := by
    rintro u x ⟨b,M,hM,hb⟩
    refine ⟨fun z => (u : ℝ)*b z,|(u:ℝ)| * M,by positivity,?_⟩
    filter_upwards [hb] with i hi
    rw [Pi.smul_apply,Rat.smul_def,← mul_sub,abs_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left hi (abs_nonneg _)

abbrev Space := (I → ℝ) ⧸ s.strips
def proj : (I → ℝ) →ₗ[ℚ] s.Space := s.strips.mkQ

theorem same {x y : I → ℝ} (h : x =ᶠ[(s.L : Filter I)] y) : s.proj x = s.proj y := by
  rw [← sub_eq_zero,← map_sub]
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  exact ⟨0,0,le_rfl,h.mono fun i he => by simp [he]⟩

theorem common (c : A → ℝ) : s.proj (c ∘ s.a) = 0 := by
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  exact ⟨c,0,le_rfl,.of_forall fun _ => by simp⟩

/-- The depth class of the log norm. The logarithm at zero has Lean's
default value zero, so multiplicativity requires eventual nonvanishing. -/
def val (t : I → ℂ) : s.Space := s.proj (fun i => Real.log ‖t i‖)

theorem val_congr {t u : I → ℂ} (h : t =ᶠ[(s.L : Filter I)] u) : s.val t = s.val u :=
  s.same (h.mono fun _ he => congrArg (fun z => Real.log ‖z‖) he)

theorem val_common (u : A → ℂ) : s.val (u ∘ s.a) = 0 := s.common (fun a => Real.log ‖u a‖)

theorem val_nonzero {t : I → ℂ} (h : s.val t ≠ 0) : ∀ᶠ i in (s.L : Filter I), t i ≠ 0 :=
  Ultrafilter.eventually_not.mpr fun he => h ((s.val_congr he).trans (s.val_common (fun _ => 0)))

theorem val_mul {t u : I → ℂ} (ht : ∀ᶠ i in (s.L : Filter I), t i ≠ 0)
    (hu : ∀ᶠ i in (s.L : Filter I), u i ≠ 0) :
    s.val (fun i => t i * u i) = s.val t + s.val u := by
  unfold val
  rw [← map_add]
  apply s.same
  filter_upwards [ht,hu] with i ht hu
  exact (congrArg Real.log (norm_mul _ _)).trans (Real.log_mul (norm_ne_zero_iff.mpr ht) (norm_ne_zero_iff.mpr hu))

theorem val_zpow (t : I → ℂ) (n : ℤ) :
    s.val (fun i => t i ^ n) = (n : ℚ) • s.val t := by
  unfold val
  rw [← map_smul]
  apply s.same
  exact .of_forall fun i => by simp only [Pi.smul_apply,Rat.smul_def,Rat.cast_intCast,norm_zpow,Real.log_zpow]

def Flat (t : I → ℂ) : Prop :=
  ∀ n : ℕ, ∀ᶠ i in (s.L : Filter I), ‖t i‖ ≤ (1/s.r i)^n

/-- A bounded sample with nonzero depth is smaller than every power of the reciprocal height. -/
theorem flat_of_val {t : I → ℂ} (ht : s.val t ≠ 0) (hb : ∀ᶠ i in (s.L : Filter I), ‖t i‖ ≤ s.r i) :
    s.Flat t := by
  intro n
  by_contra h
  apply ht
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  refine ⟨0,n+1,by positivity,?_⟩
  filter_upwards [Ultrafilter.eventually_not.mpr h,hb,s.growth.eventually (eventually_ge_atTop 1)]
    with i hi hb hr
  have hp : 0 < s.r i := zero_lt_one.trans_le hr
  have hpos : 0 < (1/s.r i)^n := by positivity
  have hle := Real.log_le_log hpos (le_of_not_ge hi)
  have hge := Real.log_le_log (hpos.trans_le (le_of_not_ge hi)) hb
  rw [Real.log_pow,one_div,Real.log_inv] at hle
  simp only [Pi.zero_apply,sub_zero,abs_le,add_mul,one_mul]
  have hlog := Real.log_nonneg hr
  have hn : 0 ≤ (n:ℝ) * Real.log (s.r i) := by positivity
  constructor <;> linarith

/-- A root with depth outside a specified subspace requires at least
one coefficient with depth outside that subspace. -/
theorem polynomial {m : ℕ} {t : I → ℂ} {c : Fin m → I → ℂ} (D : Submodule ℚ s.Space)
    (ht : s.val t ∉ D)
    (hc : ∀ᶠ i in (s.L : Filter I), (∃ j, c j i ≠ 0) ∧ ∑ j, c j i * (t i)^j.val = 0) :
    ∃ j, s.val (c j) ∉ D := by
  have ht' := s.val_nonzero (fun he => ht (he.symm ▸ D.zero_mem))
  let b (j k : Fin m) : ℚ := ((k.val : ℚ) - j.val)⁻¹
  have h : ∀ᶠ i in (s.L : Filter I), ∃ j k, |Real.log ‖t i‖ -
      (b j k : ℝ) * (Real.log ‖c j i‖ - Real.log ‖c k i‖)| ≤ 3 * Real.log (s.r i) := by
    filter_upwards [ht',hc,s.growth.eventually (eventually_ge_atTop (m:ℝ)),
      s.growth.eventually (eventually_ge_atTop 1)] with i hi hc hm hr
    let σ j := ‖c j i‖
    let g j := c j i / (σ j : ℂ)
    have he j : (σ j : ℂ) * g j = c j i := by
      by_cases h : c j i = 0
      · simp [h,σ,g]
      exact mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h))
    have hpos : ∃ j, 0 < σ j := hc.1.imp fun _ h => norm_pos_iff.mpr h
    have heq : ∑ j, (σ j : ℂ) * g j * (t i)^j.val = 0 := by simp only [he,hc.2]
    have hg j (h : 0 < σ j) : 1/s.r i ≤ ‖g j‖ ∧ ‖g j‖ ≤ s.r i := by
      have hv : ‖g j‖ = 1 := by
        rw [show g j = _ / (σ j : ℂ) from rfl,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos h]
        exact div_self h.ne'
      rw [hv]
      exact ⟨(div_le_one (zero_lt_one.trans_le hr)).mpr hr,hr⟩
    obtain ⟨j,k,_,_,_,hb⟩ := HorizontalDimension.log_balance hi (fun j => norm_nonneg _) hpos heq hg hm hr
    refine ⟨j,k,?_⟩
    simpa only [b,σ,Rat.cast_inv,Rat.cast_sub,Rat.cast_natCast,div_eq_inv_mul] using hb
  obtain ⟨j,hj⟩ := Ultrafilter.eventually_exists_iff.mp h
  obtain ⟨k,hk⟩ := Ultrafilter.eventually_exists_iff.mp hj
  have heq : s.val t = b j k • (s.val (c j) - s.val (c k)) := by
    unfold val
    rw [← map_sub,← map_smul,← sub_eq_zero,← map_sub]
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    refine ⟨0,3,by norm_num,?_⟩
    filter_upwards [hk] with i hi
    simpa only [Pi.zero_apply,sub_zero,Pi.sub_apply,Pi.smul_apply,Rat.smul_def] using hi
  by_contra! h
  exact ht (heq.symm ▸ D.smul_mem _ (D.sub_mem (h j) (h k)))

theorem Flat.zero {t : I → ℂ} (h : s.Flat t) : Tendsto t s.L (𝓝 0) := by
  have h' := h 1
  simp only [one_div,pow_one] at h'
  exact squeeze_zero_norm' h' (tendsto_inv_atTop_zero.comp s.growth)

theorem val_bounded {t : I → ℂ} (h : s.val t ≠ 0) {z : ℂ} (ht : Tendsto t s.L (𝓝 z)) :
    s.Flat t ∧ z = 0 := by
  have hb : ∀ᶠ i in (s.L : Filter I), ‖t i‖ ≤ s.r i := by
    filter_upwards [ht.norm.eventually (gt_mem_nhds (lt_add_one ‖z‖)),
      s.growth.eventually (eventually_ge_atTop (‖z‖+1))] with i hi hr
    exact hi.le.trans hr
  have hf := s.flat_of_val h hb
  exact ⟨hf,tendsto_nhds_unique ht (Flat.zero s hf)⟩

theorem val_prod {J : Type} [Fintype J] {f : J → I → ℂ}
    (hf : ∀ j, ∀ᶠ i in (s.L : Filter I), f j i ≠ 0) :
    s.val (fun i => ∏ j, f j i) = ∑ j, s.val (f j) := by
  classical
  have h (T : Finset J) : s.val (fun i => ∏ j ∈ T, f j i) = ∑ j ∈ T, s.val (f j) := by
    induction T using Finset.induction_on with
    | empty =>
      simp only [Finset.prod_empty,Finset.sum_empty]
      exact s.val_common (fun _ => 1)
    | insert j T hj ih =>
      simp only [Finset.prod_insert hj,Finset.sum_insert hj]
      rw [s.val_mul (hf j) ((eventually_all.mpr hf).mono fun i h =>
        Finset.prod_ne_zero_iff.mpr (fun j _ => h j)),ih]
  exact h Finset.univ

end Sample
end
end ZilberPink.Coordinates.Depth
