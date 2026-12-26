import ZilberPink.SpinJetDisk

/-!
# A common disk of local period correspondences

The inverse period germ realizes matrix relations near a regular point.
-/

/-!
## A common disk for matrices near a negative stabilizer

Use the inverse coordinate of the immersed conic at the original
vector, applying it to the negative of the transformed vector.
Three successive maps at the center remain in the inner disk
-/

namespace ZilberPink.Fuchsian.SpinSquare
open Matrix Coordinates Set Filter Function
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

def RayDisk.Preserves (Q : Square 3 ℚ) (R : Mat 3) : Prop :=
  ∀ v u, pairing Q (R.mulVec v) (R.mulVec u) = pairing Q v u

structure RayDisk (Q : Square 3 ℚ) (v : ℂ → Vec 3) (x : ℂ) (M : Mat 3) (W₀ : Set ℂ) where
  D : Set ℂ
  W : Set ℂ
  L : Set (Mat 3)
  F : Mat 3 → ℂ → ℂ
  D_open : IsOpen D
  W_open : IsOpen W
  L_open : IsOpen L
  D_convex : Convex ℝ D
  W_convex : Convex ℝ W
  center : x ∈ D
  matrix : M ∈ L
  inner : D ⊆ W
  outer : W ⊆ W₀
  nonzero : ∀ {t}, t ∈ W → v t ≠ 0
  injective : ∀ {t s}, t ∈ W → s ∈ W → (∃ c : ℂ, v t = c • v s) → t = s
  continuous : ContinuousOn (uncurry F) (L ×ˢ D)
  analytic : ∀ {R}, R ∈ L → AnalyticOnNhd ℂ (F R) D
  maps : ∀ {R}, R ∈ L → MapsTo (F R) D W
  image_ne : ∀ {R}, R ∈ L → ∀ {t}, t ∈ D → R.mulVec (v t) ≠ 0
  ray : ∀ {R}, R ∈ L → RayDisk.Preserves Q R → ∀ {t}, t ∈ D → rayMatch v R t (F R t)
  fixed : ∀ {R}, R ∈ L → ∀ {t}, t ∈ D → R.mulVec (v t) = -v t → F R t = t
  first : ∀ {R}, R ∈ L → F R x ∈ D
  second : ∀ {R S}, R ∈ L → S ∈ L → F R (F S x) ∈ D
  third : ∀ {R S T}, R ∈ L → S ∈ L → T ∈ L → F R (F S (F T x)) ∈ D

variable {a : Fin 3 → ℤ} {Q : Square 3 ℚ} {H M : Mat 3} {v : ℂ → Vec 3} {x : ℂ} {W₀ : Set ℂ}

private theorem three_steps {F : Mat 3 → ℂ → ℂ} (hc : ContinuousAt (uncurry F) (M, x))
    (he : F M x = x) {D : Set ℂ} (hd : D ∈ 𝓝 x) {L₀ : Set (Mat 3)} (hl : L₀ ∈ 𝓝 M) :
    ∃ L : Set (Mat 3), IsOpen L ∧ M ∈ L ∧ L ⊆ L₀ ∧
      ∀ R ∈ L, ∀ S ∈ L, ∀ T ∈ L, F R (F S (F T x)) ∈ D := by
  have ht : Tendsto (uncurry F) (𝓝 (M, x)) (𝓝 x) := by simpa [he] using hc.tendsto
  obtain ⟨A, hA, U, hU, ha⟩ := mem_nhds_prod_iff.mp (ht.eventually hd)
  obtain ⟨B, hB, V, hV, hb⟩ := mem_nhds_prod_iff.mp (ht.eventually hU)
  obtain ⟨C, hC, Z, hZ, hh⟩ := mem_nhds_prod_iff.mp (ht.eventually hV)
  obtain ⟨L, hs, ho, hm⟩ := mem_nhds_iff.mp (inter_mem hl (inter_mem hA (inter_mem hB hC)))
  refine ⟨L, ho, hm, fun _ h => (hs h).1, fun R hR S hS T hT => ?_⟩
  have h₁ : F T x ∈ V := hh (show (T, x) ∈ C ×ˢ Z from ⟨(hs hT).2.2.2, mem_of_mem_nhds hZ⟩)
  have h₂ : F S (F T x) ∈ U := hb (show (S, F T x) ∈ B ×ˢ V from ⟨(hs hS).2.2.1, h₁⟩)
  exact ha (show (R, F S (F T x)) ∈ A ×ˢ U from ⟨(hs hR).2.1, h₂⟩)

theorem MovingRay.exists_rayDisk (h : MovingRay a Q H v x) (hm : M.mulVec (v x) = -v x)
    (hw : W₀ ∈ 𝓝 x) : Nonempty (RayDisk Q v x M W₀) := by
  obtain ⟨K, hK, h₀, hi, hj⟩ := exists_coordinate h.polarized h.shape h.analytic h.nonzero h.highest h.moving h.null
  obtain ⟨S, hS, T, hT, ht⟩ := mem_nhds_prod_iff.mp hj
  have ha : ∀ᶠ t in 𝓝 x, t ∈ W₀ ∧ t ∈ S ∧ v t ∈ T ∧ v t ≠ 0 ∧ AnalyticAt ℂ v t ∧ pairing Q (v t) (v t) = 0 := by
    filter_upwards [hw, hS, h.analytic.continuousAt.eventually hT, h.analytic.continuousAt.eventually_ne h.nonzero,
      h.analytic.eventually_analyticAt, h.null] with t h₁ h₂ h₃ h₄ h₅ h₆
    exact ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩
  obtain ⟨w, hw', hW⟩ := Metric.mem_nhds_iff.mp ha
  let W := Metric.ball x w
  have hs {t s : ℂ} (h₁ : t ∈ W) (h₂ : s ∈ W) (c : ℂ) (he : v t = c • v s) : K (v t) = s :=
    ht (show (s, v t) ∈ S ×ˢ T from ⟨(hW h₂).2.1,(hW h₁).2.2.1⟩) c he
  let A := fun z : Mat 3 × ℂ => -z.1.mulVec (v z.2)
  have hA (R : Mat 3) (t : ℂ) (hh : t ∈ W) : ContinuousAt A (R, t) := by
    have hc : Continuous (fun z : Mat 3 × Vec 3 => -z.1.mulVec z.2) :=
      (continuous_fst.matrix_mulVec continuous_snd).neg
    have hv : ContinuousAt v t := (hW hh).2.2.2.2.1.continuousAt
    have hy : ContinuousAt (fun z : Mat 3 × ℂ => (z.1, v z.2)) (R, t) :=
      continuousAt_fst.prodMk (hv.comp_of_eq continuousAt_snd rfl)
    have h' := hc.continuousAt.comp hy
    exact h'
  have he : A (M, x) = v x := by simp only [A, hm, neg_neg]
  have hk : ∀ᶠ z in 𝓝 (v x), K z ∈ W ∧ AnalyticAt ℂ K z ∧ z ≠ 0 ∧
      (pairing Q z z = 0 → ∃ c : ℂ, z = c • v (K z)) := by
    have hk' : Tendsto K (𝓝 (v x)) (𝓝 x) := by simpa only [h₀] using hK.continuousAt.tendsto
    exact (hk'.eventually (Metric.ball_mem_nhds x hw')).and
      (hK.eventually_analyticAt.and ((eventually_ne_nhds h.nonzero).and hi))
  have hAc := hA M x (Metric.mem_ball_self hw')
  obtain ⟨U, hU, B, hB, hv⟩ := mem_nhds_prod_iff.mp (hAc.eventually (he.symm ▸ hk))
  obtain ⟨d, hd, hD⟩ := Metric.mem_nhds_iff.mp (inter_mem hB (Metric.ball_mem_nhds x hw'))
  let D := Metric.ball x d
  let F := fun R t => K (A (R, t))
  have hfix : F M x = x := by simp only [F, he, h₀]
  have hc : ContinuousAt (uncurry F) (M, x) := by
    have h' := hK.continuousAt.comp_of_eq hAc he
    exact h'
  obtain ⟨L, hL, hM, hLU, h₃⟩ := three_steps hc hfix (Metric.ball_mem_nhds x hd) hU
  have hj {R : Mat 3} (hR : R ∈ L) {t : ℂ} (h' : t ∈ D) :=
    hv (show (R, t) ∈ U ×ˢ B from ⟨hLU hR,(hD h').1⟩)
  refine ⟨⟨D, W, L, F, Metric.isOpen_ball, Metric.isOpen_ball, hL, convex_ball _ _, convex_ball _ _,
    Metric.mem_ball_self hd, hM, fun _ h' => (hD h').2, fun _ h' => (hW h').1,
    fun h' => (hW h').2.2.2.1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun hR hS hT => h₃ _ hR _ hS _ hT⟩⟩
  · rintro t s h₁ h₂ ⟨c, he⟩
    exact (hs h₁ h₁ 1 (one_smul _ _).symm).symm.trans (hs h₁ h₂ c he)
  · rintro ⟨R, t⟩ ⟨hR, ht⟩
    have h' := (hj hR ht).2.1.continuousAt.comp (hA R t (hD ht).2)
    exact h'.continuousWithinAt
  · intro R hR t ht
    have hh := (R.mulVecLin.toContinuousLinearMap.analyticAt (v t)).comp (hW (hD ht).2).2.2.2.2.1
    exact (hj hR ht).2.1.comp_of_eq hh.neg rfl
  · exact fun hR t ht => (hj hR ht).1
  · exact fun hR t ht => neg_ne_zero.mp (hj hR ht).2.2.1
  · intro R hR hq t ht
    have hn : pairing Q (A (R, t)) (A (R, t)) = 0 := by
      rw [show pairing Q (A (R, t)) (A (R, t)) = pairing Q (R.mulVec (v t)) (R.mulVec (v t)) by
        simp [pairing, A], hq]
      exact (hW (hD ht).2).2.2.2.2.2
    obtain ⟨c, hc⟩ := (hj hR ht).2.2.2 hn
    change -R.mulVec (v t) = c • v (F R t) at hc
    exact ⟨-c, by rw [neg_smul,←hc, neg_neg]⟩
  · intro R _ t ht he
    simp only [F, A, he, neg_neg]
    exact hs (hD ht).2 (hD ht).2 1 (one_smul _ _).symm
  · intro R hR
    simpa only [hfix] using h₃ R hR M hM M hM
  · intro R S hR hS
    simpa only [hfix] using h₃ R hR S hS M hM

end
end ZilberPink.Fuchsian.SpinSquare

/-!
## Matrix relations give identities of period germs
-/

namespace ZilberPink.Fuchsian.SpinSquare.RayDisk
open Matrix Coordinates Set Filter Function
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {Q : Square 3 ℚ} {v : ℂ → Vec 3} {x : ℂ} {M : Mat 3} {W₀ : Set ℂ}
    (A : RayDisk Q v x M W₀) {R S T : Mat 3} {t : ℂ}

theorem involution (hr : R ∈ A.L) (hq : Preserves Q R) (he : R*R = 1)
    (ht : t ∈ A.D) (hf : A.F R t ∈ A.D) : A.F R ∘ A.F R =ᶠ[𝓝 t] id := by
  filter_upwards [A.D_open.mem_nhds ht, (A.analytic hr t ht).continuousAt.eventually (A.D_open.mem_nhds hf)] with z hz hh
  have hm := (A.ray hr hq hh).mul (A.ray hr hq hz)
  rw [he, rayMatch, one_mulVec] at hm
  exact (A.injective (A.inner hz) (A.maps hr hh) hm).symm

theorem deriv_ne (hr : R ∈ A.L) (hq : Preserves Q R) (he : R*R = 1)
    (ht : t ∈ A.D) (hf : A.F R t ∈ A.D) : deriv (A.F R) t ≠ 0 := by
  have hh := ((A.analytic hr _ hf).differentiableAt.hasDerivAt.comp t
    (A.analytic hr _ ht).differentiableAt.hasDerivAt).deriv
  rw [(A.involution hr hq he ht hf).deriv_eq, deriv_id] at hh
  intro h
  rw [h, mul_zero] at hh
  exact one_ne_zero hh

private theorem ray_nonzero (hr : R ∈ A.L) (hq : Preserves Q R) (ht : t ∈ A.D) :
    ∃ c : ℂ, c ≠ 0 ∧ R.mulVec (v t) = c • v (A.F R t) := by
  obtain ⟨c, hc⟩ := A.ray hr hq ht
  exact ⟨c, fun he => A.image_ne hr ht (by rw [hc, he, zero_smul]), hc⟩

/-- Recognize the chosen parameter when two disk constructions overlap. -/
theorem unique (hr : R ∈ A.L) (hq : Preserves Q R) (ht : t ∈ A.D) {s : ℂ}
    (hs : s ∈ A.W) (hm : rayMatch v R t s) : A.F R t = s := by
  obtain ⟨a, ha, he⟩ := A.ray_nonzero hr hq ht
  obtain ⟨b, hb⟩ := hm
  apply A.injective (A.maps hr ht) hs
  exact ⟨a⁻¹*b, by rw [←smul_smul,←hb, he, smul_smul, inv_mul_cancel₀ ha, one_smul]⟩

private theorem triple_ray (hr : R ∈ A.L) (hs : S ∈ A.L) (ht : T ∈ A.L)
    (hR : Preserves Q R) (hS : Preserves Q S) (hT : Preserves Q T) :
    ∀ᶠ z in 𝓝 x, A.F R (A.F S (A.F T z)) ∈ A.W ∧ ∃ c : ℂ, c ≠ 0 ∧
      (R*S*T).mulVec (v z) = c • v (A.F R (A.F S (A.F T z))) := by
  have h₁ := (A.analytic ht x A.center).continuousAt
  have h₂ := (A.analytic hs _ (A.first ht)).continuousAt.comp h₁
  filter_upwards [A.D_open.mem_nhds A.center, h₁.eventually (A.D_open.mem_nhds (A.first ht)),
    h₂.eventually (A.D_open.mem_nhds (A.second hs ht))] with z hz htz hstz
  obtain ⟨a, ha, he⟩ := A.ray_nonzero ht hT hz
  obtain ⟨b, hb, hf⟩ := A.ray_nonzero hs hS htz
  change A.F S (A.F T z) ∈ A.D at hstz
  obtain ⟨c, hc, hg⟩ := A.ray_nonzero hr hR hstz
  refine ⟨A.maps hr hstz, a*(b*c), mul_ne_zero ha (mul_ne_zero hb hc), ?_⟩
  rw [←mulVec_mulVec,←mulVec_mulVec, he, mulVec_smul, hf, mulVec_smul, mulVec_smul, hg, smul_smul, smul_smul, mul_assoc]

theorem triple (hr : R ∈ A.L) (hs : S ∈ A.L) (ht : T ∈ A.L)
    (hR : Preserves Q R) (hS : Preserves Q S) (hT : Preserves Q T) (he : R*S*T = T*S*R) :
    A.F R ∘ A.F S ∘ A.F T =ᶠ[𝓝 x] A.F T ∘ A.F S ∘ A.F R := by
  filter_upwards [A.triple_ray hr hs ht hR hS hT, A.triple_ray ht hs hr hT hS hR] with z h₁ h₂
  obtain ⟨hz, a, ha, he₁⟩ := h₁
  obtain ⟨hw, b, _, he₂⟩ := h₂
  rw [he, he₂] at he₁
  apply A.injective hz hw
  exact ⟨a⁻¹*b, by rw [←smul_smul, he₁, smul_smul, inv_mul_cancel₀ ha, one_smul]⟩

end
end ZilberPink.Fuchsian.SpinSquare.RayDisk
