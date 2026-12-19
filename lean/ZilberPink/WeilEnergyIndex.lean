import ZilberPink.WeilEnergyBound
import ZilberPink.CharacterPositiveIndex

/-!
# The character index test without energy data

Only the marked configurations, the degree of the reduced cover
and the fixed rank enter the required precision.
-/

namespace ZilberPink.Energy.Characters.Family

open Set Coordinates Coordinates.AffineLine PathCover Cut

theorem HeightBound.mono {B : Type} [TopologicalSpace B] [LocPathConnectedSpace B]
    {P : Finset ℂ} {q : ℕ} {D : Family B q} {π : B → punctured P}
    {b : (D.sheets ℤ).Total} {t : ℝ} {W : PuncturedLine (puncturedCover P (π b.proj)) P (PathCover.point (π b.proj)) t}
    {K K' : ℝ} (h : D.HeightBound b W K) (hk : K ≤ K') : D.HeightBound b W K' := by
  intro L hL x hx
  have hv := h L hL x hx
  have ht := mul_le_mul_of_nonneg_right hk (show 0 ≤ 1+L by positivity)
  exact ⟨hv.base,hv.deck,hv.scale.trans ht,hv.nonempty,
    fun z hz => (hv.size z hz).trans (Real.exp_le_exp.mpr ht),
    fun z hz y hy he => (Real.exp_le_exp.mpr (neg_le_neg ht)).trans (hv.gap z hz y hy he)⟩

theorem exists_variation_precision (r : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {B : Type} [TopologicalSpace B] [LocPathConnectedSpace B] [T2Space B]
      {P : Finset ℂ} {q : ℕ} (D : Family B q) {π : B → punctured P}, IsCoveringMap π →
      ∀ (_ : D.Branches π) (b : (D.sheets ℤ).Total) (m d : ℕ) {t : ℝ}
      (W : PuncturedLine (puncturedCover P (π b.proj)) P (PathCover.point (π b.proj)) t)
      (V : Variation (model (D.X b.proj).P) r),
      0 < V.data.p (whole (Space (D.X b.proj).P)) →
      (∀ a, (V.loopMatrices (classicalLine _) (D.X b.proj).w a).trace = (b.label a : ℂ)) →
      (π ⁻¹' {π b.proj}).Finite → (D.fiber (D.reduced m b) π).ncard ≤ d →
      ∀ {K : ℝ}, 1+(r:ℝ) ≤ K → 1+(q:ℝ) ≤ K → 1+(P.card:ℝ) ≤ K → (d:ℝ) ≤ K → 1+t ≤ K →
      D.HeightBound b W K → C*K^232 < m →
      (D.fiber b π).Finite ∧ (D.fiber b π).ncard = (D.fiber (D.reduced m b) π).ncard ∧
        D.stabilizer b = D.stabilizer (D.reduced m b) ∧
        ∃ e : (D.system b).Total ≃ₜ (D.system (D.reduced m b)).Total, ⇑e = D.reduce m b := by
  obtain ⟨N,hN,hn⟩ := exists_wholeEnergy_budget r
  obtain ⟨C,hC,h⟩ := uniform_precision
  refine ⟨C*N^58,by positivity,?_⟩
  intro B _ _ _ P q D π hc H b m d t W V hV htr hp hd K hr hq hcard hd' ht hl hm
  have hK : 1 ≤ K := (le_add_of_nonneg_right (Nat.cast_nonneg _)).trans hr
  have hk : K ≤ (N:ℝ)*K^4 := calc
    _ ≤ K^4 := by simpa using (pow_le_pow_right₀ hK (show 1 ≤ 4 by norm_num))
    _ ≤ _ := le_mul_of_one_le_left (by positivity) (by exact_mod_cast hN)
  let X := D.X b.proj
  have hX : PuncturedLine X.cover X.P (PathCover.point X.w) K := by
    simpa only [add_zero,mul_one] using hl 0 le_rfl b.proj (mem_insert _ _)
  have hs : 1+(X.P.card : ℝ) ≤ K := by rw [D.card_sites]; exact hq
  obtain ⟨hi,he⟩ := hn V X.w hX hV.ne' hs le_rfl
  refine D.stabilizer_of_positive_variation hc H b m d W V hV htr hp hd
    ⟨hr.trans hk,hq.trans hk,hcard.trans hk,hd'.trans hk,ht.trans hk,hi,he⟩ (hl.mono hk) (h _ m ?_)
  simpa only [mul_pow,← pow_mul,show 4*58 = 232 from rfl,mul_assoc] using hm

end ZilberPink.Energy.Characters.Family
