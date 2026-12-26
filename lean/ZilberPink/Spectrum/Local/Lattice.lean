import ZilberPink.Spectrum.Homogeneity
import ZilberPink.Spectrum.Local.Product

/-!
# Height exclusion from placements on the integer lattice

In §A3 of OpenAI's *Adelic comparison for tensors and Hodge
filtrations*, moving the legs changes the logarithmic spectral
gap by a uniform amount per copy. The error depends only on the
format, so the same placement works for all possible decompositions.
-/

namespace ZilberPink.Spectrum
open Tensor Filter
noncomputable section
variable {ι : Type} {K V : Type*} [Fintype ι] [DecidableEq ι] [Field K]

namespace Local

/-- The thresholds, norms and weights are independent of placement.
Only the spectral gap needs to be transferred. -/
theorem height_of_price_approx [Nonempty ι] (f : Tensor ι K →+* ℝ) (hf : MonotoneMap (· ≤ ·) f)
    (F : V → LocalNorm ι K) (w : V → ℝ) (A : Regular ι K) (s : Finset V) (b : ℝ)
    {p : ℝ} (hp : 0 < p)
    (approx : ∀ ε : ℝ, 0 < ε → ∃ (g : Tensor ι K →+* ℝ) (q : ℝ), 0 < q ∧
      HeightExclusion g F w A s b ∧ ∀ (n : ℕ) (u : (A.val.power n).Index → K),
        let T := ofRaw {A.val.power n with val := u}
        |p * Real.log (f T) - q * Real.log (g T)| ≤ ε*n) :
    HeightExclusion f F w A s b := by
  intro δ hδ a ha
  obtain ⟨g, q, hq, hg, hh⟩ := approx (p*δ/4) (by positivity)
  let d := (p*δ/2)/q
  have hd : 0 < d := by positivity
  have he : q*d = p*δ/2 := mul_div_cancel₀ _ hq.ne'
  filter_upwards [hg d hd a ha] with n hn
  intro h
  apply hn
  intro v hv
  obtain ⟨E,Z,hs,hZ,hE⟩ := h v hv
  refine ⟨E,Z,hs,?_,hE⟩
  let T := ofRaw {A.val.power n with val := Z}
  change g T ≤ _
  by_cases hT : T = 0
  · rw [hT, map_zero]
    positivity
  have hft : 0 < f T := zero_lt_one.trans_le (by simpa using hf _ _ (Tensor.bounded.one hT))
  rw [← Real.exp_nat_mul] at hZ ⊢
  have hl := (Real.log_le_iff_le_exp hft).mpr hZ
  have hu := (abs_le.mp (hh n Z)).1
  have ht := (abs_le.mp (hh n (A.val.power n).val)).2
  change -(p*δ/4*n) ≤ p*Real.log (f T) - q*Real.log (g T) at hu
  change p*Real.log (f (ofRaw (A.val.power n))) - q*Real.log (g (ofRaw (A.val.power n))) ≤ _ at ht
  rw [Tensor.power, map_pow, map_pow, Real.log_pow, Real.log_pow] at ht
  apply Real.le_exp_of_log_le
  apply (mul_le_mul_iff_right₀ hq).mp
  linarith only [mul_le_mul_of_nonneg_left hl hp.le, hu, ht, congrArg (fun a : ℝ => a*n) he]

end Local

namespace ModularFamily
open SpectralFamily
variable [NumberField K] [Nontrivial ι] {W : Config ℂ → ℝ} (G : ModularFamily K W)
  (hw : ∀ C, 0 ≤ W C) (hd : ∀ x y, W (Config.pair x y) = dist x y)
  (hdil : ∀ (t : ℝ), 0 ≤ t → ∀ C x, G.prices (C.move (t • ·)) x = t * G.prices C x)

private def snap (x : ℂ) : ℂ := ⟨(⌊x.re⌋:ℤ), (⌊x.im⌋:ℤ)⟩

private theorem snap_dist (x : ℂ) : dist x (snap x) ≤ 2 := by
  have hs (r : ℝ) : |r-(⌊r⌋:ℤ)| ≤ 1 := by
    rw [abs_of_nonneg (sub_nonneg.mpr (Int.floor_le _))]
    linarith only [Int.lt_floor_add_one r]
  rw [dist_eq_norm]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  change |x.re - (⌊x.re⌋:ℤ)| + |x.im - (⌊x.im⌋:ℤ)| ≤ 2
  linarith only [hs x.re, hs x.im]

private def logSize (A : Raw ι K) := ∑ i, Real.log (Fintype.card (A.site i))

omit [NumberField K] [Nontrivial ι] [DecidableEq ι] in
private theorem size_power (A : Raw ι K) (n : ℕ) (u : (A.power n).Index → K) :
    logSize {A.power n with val := u} = n * logSize A := by
  unfold logSize
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  change Real.log (Fintype.card (Fin n → A.site i)) = _
  rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow]

omit [DecidableEq ι] [Nontrivial ι] in
private theorem separate_sites (o : ι) (u : ι → ℂ) (hu : u o = 0) :
    ∃ g : ι → ℂ, g o = 0 ∧ (∀ i, ∃ x y : ℤ, (g i).re = x ∧ (g i).im = y) ∧
      Function.Injective g ∧ ∀ i, dist (u i) (g i) ≤ 2*Fintype.card ι+1 := by
  let e := Fintype.equivFin ι
  let m := Fintype.card ι
  have hm : (0:ℝ) < m := Nat.cast_pos.mpr (Nat.zero_lt_of_lt (e o).isLt)
  let a (i : ι) : ℤ := (e i).val
  let b (i : ι) := ⌊(u i).re / m⌋
  let c (i : ι) := (m:ℤ) * b i + a i - a o
  let g (i : ι) : ℂ := ⟨c i, (⌊(u i).im⌋:ℤ)⟩
  have ha (i : ι) : 0 ≤ a i ∧ a i < (m:ℤ) := ⟨Nat.cast_nonneg _, Nat.cast_lt.mpr (e i).isLt⟩
  refine ⟨g, ?_, fun i => ⟨_,_,rfl,rfl⟩, ?_, fun i => ?_⟩
  · apply Complex.ext <;> simp [g,c,b,hu]
  · intro i j h
    have hij : c i = c j := Int.cast_injective (congrArg Complex.re h)
    have he : (m:ℤ)*b i + a i = m*b j + a j := sub_left_inj.mp hij
    have hd := congrArg (fun x : ℤ => x % (m:ℤ)) he
    have hd' : a i = a j := by
      simpa [Int.add_emod, Int.emod_eq_of_lt (ha i).1 (ha i).2, Int.emod_eq_of_lt (ha j).1 (ha j).2] using hd
    exact e.injective (Fin.ext (Nat.cast_injective hd'))
  have hl : (b i:ℝ)*m ≤ (u i).re := (le_div_iff₀ hm).mp (Int.floor_le _)
  have hr : (u i).re < ((b i:ℝ)+1)*m := (div_lt_iff₀ hm).mp (Int.lt_floor_add_one _)
  have ht (j : ι) : (0:ℝ) ≤ a j ∧ (a j:ℝ) < m := by exact_mod_cast ha j
  have hs : |(u i).re - (g i).re| ≤ 2 * (m:ℝ) := by
    change |(u i).re - (c i:ℝ)| ≤ _
    simp only [c, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_natCast, abs_le]
    constructor <;> linarith only [hl, hr, (ht i).1, (ht i).2, (ht o).1, (ht o).2]
  have hz : |(u i).im - (g i).im| ≤ 1 := by
    change |(u i).im - (⌊(u i).im⌋:ℤ)| ≤ 1
    rw [abs_of_nonneg (sub_nonneg.mpr (Int.floor_le _))]
    linarith only [Int.lt_floor_add_one (u i).im]
  rw [dist_eq_norm]
  exact (Complex.norm_le_abs_re_add_abs_im _).trans (add_le_add hs hz)

include hw hd hdil

private theorem prices_of_cover (o : ι) (f : ι → ℂ) (hp : 0 < W (Config.of f))
    (A : Raw ι K) {ε : ℝ} (hε : 0 < ε) (P : (ι → ℂ) → Prop) (r : ℝ)
    (cover : ∀ s : ℝ, ∃ g, P g ∧ ∀ i, dist (s • (f i + -f o)) (g i) ≤ r) :
    ∃ (g : ι → ℂ) (N : ℕ), 0 < N ∧ P g ∧ 0 < W (Config.of g) ∧
      ∀ (n : ℕ) (u : (A.power n).Index → K),
        let T := ofRaw {A.power n with val := u}
        |G.prices (Config.of f) T - G.prices (Config.of g) T / N| ≤ ε*n := by
  let D : Raw ι K := Raw.diagonal 2
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let c := r * logSize D / (W (Config.of f) * Real.log 2)
  let d := r * logSize A / ε
  obtain ⟨N, hN⟩ := exists_nat_gt (max 0 (max c d))
  have hn : (0:ℝ) < N := (le_max_left _ _).trans_lt hN
  have hv := (le_max_right _ _).trans_lt hN
  have hc : r * logSize D < (N:ℝ) * (W (Config.of f) * Real.log 2) :=
    (div_lt_iff₀ (mul_pos hp hl)).mp ((le_max_left c d).trans_lt hv)
  have ha : r * logSize A ≤ (N:ℝ) * ε :=
    (div_le_iff₀ hε).mp ((le_max_right c d).trans hv.le)
  let t (i : ι) := (N:ℝ) • (f i + -f o)
  obtain ⟨g, hg, hdist⟩ := cover N
  have hb (B : Raw ι K) :
      |(N:ℝ) * G.prices (Config.of f) (ofRaw B) - G.prices (Config.of g) (ofRaw B)| ≤ r*logSize B := by
    rw [← G.translate hw hd (Config.of f) (ofRaw B) (-f o), ← hdil (N:ℝ) hn.le]
    refine (G.transport hw B t g).trans ?_
    rw [logSize, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [hd]
    exact mul_le_mul_of_nonneg_right (hdist i) (Real.log_natCast_nonneg _)
  have hpos : 0 < W (Config.of g) := by
    have h := (abs_le.mp (hb D)).2
    simp only [prices, D, Tensor.diagonal, Nat.cast_ofNat, map_ofNat] at h
    apply (mul_pos_iff_of_pos_right hl).mp
    linarith only [h, hc]
  refine ⟨g, N, Nat.cast_pos.mp hn, hg, hpos, fun n u => ?_⟩
  let B := {A.power n with val := u}
  have h := hb B
  rw [show logSize B = n * logSize A from size_power A n u] at h
  let x := G.prices (Config.of f) (ofRaw B)
  let y := G.prices (Config.of g) (ofRaw B)
  change |x - y / N| ≤ ε*n
  rw [show x-y/N = ((N:ℝ)*x-y)/N by rw [sub_div, mul_div_cancel_left₀ _ hn.ne'],
    abs_div, abs_of_pos hn, div_le_iff₀ hn]
  refine h.trans ?_
  linarith only [mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg n)]

/-- All entries in an entire power format are controlled at once.
Translate the distinguished leg to zero, dilate by a positive
integer and round both coordinates. Coincidences are preserved. -/
theorem lattice_prices (o : ι) (f : ι → ℂ) (hp : 0 < W (Config.of f))
    (A : Raw ι K) {ε : ℝ} (hε : 0 < ε) :
    ∃ (g : ι → ℂ) (N : ℕ), 0 < N ∧ g o = 0 ∧
      (∀ i, ∃ x y : ℤ, (g i).re = x ∧ (g i).im = y) ∧
      (∀ i j, f i = f j → g i = g j) ∧ 0 < W (Config.of g) ∧
      ∀ (n : ℕ) (u : (A.power n).Index → K),
        let T := ofRaw {A.power n with val := u}
        |G.prices (Config.of f) T - G.prices (Config.of g) T / N| ≤ ε*n := by
  let P (g : ι → ℂ) := g o = 0 ∧ (∀ i, ∃ x y : ℤ, (g i).re = x ∧ (g i).im = y) ∧
    (∀ i j, f i = f j → g i = g j)
  have ht (s : ℝ) : ∃ g, P g ∧ ∀ i, dist (s • (f i + -f o)) (g i) ≤ 2 := by
    let g (i : ι) := snap (s • (f i + -f o))
    refine ⟨g, ⟨?_, fun i => ⟨_,_,rfl,rfl⟩, fun i j h => by simp only [g,h]⟩, fun _ => snap_dist _⟩
    apply Complex.ext <;> simp [g,snap]
  obtain ⟨g, N, hn, ⟨ho, hi, he⟩, hg, hb⟩ := G.prices_of_cover hw hd hdil o f hp A hε P 2 ht
  exact ⟨g, N, hn, ho, hi, he, hg, hb⟩

/-- It suffices to test positive-width lattice configurations with
one prescribed leg at zero. The local norms are unchanged. -/
theorem height_of_lattice (o : ι) (F : V → LocalNorm ι K) (w : V → ℝ)
    (A : Regular ι K) (s : Finset V) (b : ℝ)
    (hh : ∀ g : ι → ℂ, g o = 0 → (∀ i, ∃ x y : ℤ, (g i).re = x ∧ (g i).im = y) →
      0 < W (Config.of g) → Local.HeightExclusion (G.eval (Config.of g)) F w A s b)
    (f : ι → ℂ) (hp : 0 < W (Config.of f)) :
    Local.HeightExclusion (G.eval (Config.of f)) F w A s b := by
  refine Local.height_of_price_approx (G.eval (Config.of f))
    (fun _ _ h => G.mono (Config.of f) _ _ (blocked_of_le h)) F w A s b hp ?_
  intro ε hε
  obtain ⟨g, N, hn, ho, hi, _, hg, hb⟩ := G.lattice_prices hw hd hdil o f hp A.val hε
  refine ⟨G.eval (Config.of g), W (Config.of g) / N, by positivity, hh g ho hi hg, fun n u => ?_⟩
  simpa only [prices, div_mul_eq_mul_div] using hb n u

/-- Testing only injective lattice placements also suffices, even
when labels coincide at the desired placement. Distinct residues
in the real coordinate separate the legs at bounded distance. -/
theorem height_of_injective_lattice (o : ι) (F : V → LocalNorm ι K) (w : V → ℝ)
    (A : Regular ι K) (s : Finset V) (b : ℝ)
    (hh : ∀ g : ι → ℂ, g o = 0 → Function.Injective g →
      (∀ i, ∃ x y : ℤ, (g i).re = x ∧ (g i).im = y) →
      0 < W (Config.of g) → Local.HeightExclusion (G.eval (Config.of g)) F w A s b)
    (f : ι → ℂ) (hp : 0 < W (Config.of f)) :
    Local.HeightExclusion (G.eval (Config.of f)) F w A s b := by
  refine Local.height_of_price_approx (G.eval (Config.of f))
    (fun _ _ h => G.mono (Config.of f) _ _ (blocked_of_le h)) F w A s b hp ?_
  intro ε hε
  let P (g : ι → ℂ) := g o = 0 ∧ (∀ i, ∃ x y : ℤ, (g i).re = x ∧ (g i).im = y) ∧ Function.Injective g
  have ht (s : ℝ) : ∃ g, P g ∧ ∀ i, dist (s • (f i + -f o)) (g i) ≤ 2*Fintype.card ι+1 := by
    obtain ⟨g, ho, hi, hj, hb⟩ := separate_sites o (fun i => s • (f i + -f o)) (by simp)
    exact ⟨g, ⟨ho, hi, hj⟩, hb⟩
  obtain ⟨g, N, hn, ⟨ho, hi, hj⟩, hg, hb⟩ := G.prices_of_cover hw hd hdil o f hp A.val hε P _ ht
  refine ⟨G.eval (Config.of g), W (Config.of g) / N, by positivity, hh g ho hj hi hg, fun n u => ?_⟩
  simpa only [prices, div_mul_eq_mul_div] using hb n u

end ModularFamily
end
end ZilberPink.Spectrum
