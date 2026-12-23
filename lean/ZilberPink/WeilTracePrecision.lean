import ZilberPink.WeilTraceNearby
import ZilberPink.CharacterZero
import ZilberPink.WeilEnergyIndex
import ZilberPink.CharacterIndex

/-!
# Character lifting from a nearby Hodge realization

A Hodge realization in any nearby marking suffices. The
reciprocal sign is used only for an infinite-image character.
-/

/-!
## Uniform energy at the target of a change of marking

Either all traces are bounded by the rank, or the energy of the
transported character is positive. The inverse energy bound
uses only the target configuration.
-/

namespace ZilberPink.Energy.Characters.Plane

open Set PathCover Coordinates AffineLine

theorem exists_nearHodge_budget (r : ℕ) :
    ∃ N : ℕ, 0 < N ∧ ∀ (X : Plane) {χ : X.G → ℤ}, χ ∈ X.nearHodge r →
      ∀ {t K : ℝ}, Cut.PuncturedLine X.cover X.P (PathCover.point X.w) t → 1 + (X.P.card:ℝ) ≤ K → t ≤ K →
        TraceOver X r χ ∧ ((∀ a, |χ a| ≤ (r:ℤ)) ∨
          Positive X r χ ∧ 1 + 4*value X r χ ≤ N*K^4 ∧ (value X r χ)⁻¹ ≤ N*K^4) := by
  obtain ⟨A,hA,ha⟩ := exists_nearHodge_bound r
  obtain ⟨B,hB,hb⟩ := exists_inverse_bound_of_gap r
  obtain ⟨N,hN⟩ := exists_nat_gt (1+4*A+B)
  have hpos : 0 < N := by exact_mod_cast (show 0 < (N:ℝ) by linarith only [hN,hA,hB])
  refine ⟨N,hpos,?_⟩
  intro X χ hχ t K W hq ht
  obtain ⟨ρ,hρ,hr,hne,hE⟩ := ha X hχ
  refine ⟨hr,?_⟩
  by_cases hf : (range ρ).Finite
  · left
    intro a
    have hh := trace_le_of_finite (X := X) hf a
    rw [hρ.tr,Complex.norm_intCast] at hh
    exact_mod_cast hh
  right
  haveI := hρ.semi
  have hs : Arithmetic.TraceSeparates ρ := fun _ ha hz => Arithmetic.matrix_trace_separates ρ ha hz
  have he := W.compact_le_whole hne
  change Cut.compactEnergy X.cover ρ X.P t / 16 ≤ Cut.wholeEnergy X.cover ρ at he
  have hp : Positive X r χ := ⟨ρ,hρ,hne,by linarith only [W.energy_pos ρ χ hf hs hρ.tr,he]⟩
  refine ⟨hp,?_⟩
  rw [hp.energy_eq hρ]
  have hk : 1 ≤ K := (le_add_of_nonneg_right (Nat.cast_nonneg _)).trans hq
  have hn : 0 ≤ K^4 := by positivity
  have hu : (X.P.card:ℝ)^2 ≤ K^4 := (pow_le_pow_left₀ (by positivity)
    (show (X.P.card:ℝ) ≤ K by linarith only [hq]) 2).trans (pow_le_pow_right₀ hk (by norm_num))
  constructor
  · linarith only [hE,mul_le_mul_of_nonneg_left hu hA.le,one_le_pow₀ hk (n := 4),
      mul_le_mul_of_nonneg_right (show 1+4*A ≤ (N:ℝ) by linarith only [hN,hB]) hn]
  have hh : Cut.compactEnergy X.cover ρ X.P t ≤ 16*Cut.wholeEnergy X.cover ρ := by linarith only [he]
  have hg := (W.energy_gap ρ χ hf hs hρ.tr).trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hh)
    (mul_nonneg (by positivity) (Cut.coefficient_nonneg _ W.scale)))
  exact (hb W.scale hg hq ht).trans (mul_le_mul_of_nonneg_right (by linarith only [hN,hA]) hn)

end ZilberPink.Energy.Characters.Plane

/-! ## Lifting the character -/

namespace ZilberPink.Energy.Characters.Family

open Set Coordinates Coordinates.AffineLine PathCover Cut

theorem exists_nearHodge_precision (r : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {B : Type} [TopologicalSpace B] [LocPathConnectedSpace B] [T2Space B]
      {P : Finset ℂ} {q : ℕ} (D : Family B q) {π : B → punctured P}, IsCoveringMap π →
      ∀ (_ : D.Branches π) (b : (D.sheets ℤ).Total) (m d : ℕ) {t : ℝ}
      (W : PuncturedLine (puncturedCover P (π b.proj)) P (PathCover.point (π b.proj)) t)
      (_ : b.label ∈ (D.X b.proj).nearHodge r),
      (π ⁻¹' {π b.proj}).Finite → (D.fiber (D.reduced m b) π).ncard ≤ d →
      ∀ {K : ℝ}, 1+(r:ℝ) ≤ K → 1+(q:ℝ) ≤ K → 1+(P.card:ℝ) ≤ K → (d:ℝ) ≤ K → 1+t ≤ K →
      D.HeightBound b W K → C*K^232 < m →
      (D.fiber b π).Finite ∧ (D.fiber b π).ncard = (D.fiber (D.reduced m b) π).ncard ∧
        D.stabilizer b = D.stabilizer (D.reduced m b) ∧
        ∃ e : (D.system b).Total ≃ₜ (D.system (D.reduced m b)).Total, ⇑e = D.reduce m b := by
  obtain ⟨N,hN,hn⟩ := Plane.exists_nearHodge_budget r
  obtain ⟨C,hC,h⟩ := uniform_precision
  refine ⟨C*N^58+2,by positivity,?_⟩
  intro B _ _ _ P q D π hc H b m d t W hnear hp hd K hr hq hcard hd' ht hl hm
  have hK : 1 ≤ K := (le_add_of_nonneg_right (Nat.cast_nonneg _)).trans hr
  have hk : K ≤ (N:ℝ)*K^4 := calc
    _ ≤ K^4 := by simpa using (pow_le_pow_right₀ hK (show 1 ≤ 4 by norm_num))
    _ ≤ _ := le_mul_of_one_le_left (by positivity) (by exact_mod_cast hN)
  let X := D.X b.proj
  have hX : PuncturedLine X.cover X.P (PathCover.point X.w) K := by
    simpa only [add_zero,mul_one] using hl 0 le_rfl b.proj (mem_insert _ _)
  have hs : 1+(X.P.card : ℝ) ≤ K := by rw [D.card_sites]; exact hq

  obtain ⟨htr,hb | ⟨hpos,hi,he⟩⟩ := hn X hnear hX hs le_rfl
  · have hh : (2*r : ℕ) < m := by
      have hh' := pow_le_pow_right₀ hK (show 1 ≤ 232 by norm_num)
      rw [pow_one] at hh'
      have hv : 0 ≤ C*(N:ℝ)^58 * K^232 := by positivity
      exact_mod_cast (show 2*(r:ℝ) < (m:ℝ) by linarith only [hh',hv,hr,hm])
    have hh' : 2*(r:ℤ) < (2:ℤ)^m := by exact_mod_cast hh.trans Nat.lt_two_pow_self
    have hu := D.bijective_of_bounded b m (fun a => (mul_le_mul_of_nonneg_left (hb a) (by norm_num)).trans_lt hh')
    have hf := D.finite_reduced π b m H.npos htr hp
    have hz : MapsTo (D.reduce m b) (D.fiber b π) (D.fiber (D.reduced m b) π) := fun _ hh => hh
    have heq := D.stabilizer_eq m b hu.1
    refine ⟨Finite.of_injOn hz hu.1.injOn hf,?_,heq,D.homeomorphic m b hu⟩
    have him : D.reduce m b '' D.fiber b π = D.fiber (D.reduced m b) π := by
      refine Subset.antisymm hz.image_subset ?_
      intro y hy
      obtain ⟨x,rfl⟩ := hu.2 y
      exact ⟨x,hy,rfl⟩
    rw [← him,hu.1.injOn.ncard_image]
  have hmil : C*(N:ℝ)^58*K^232 < m :=
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 2)) (by positivity)).trans_lt hm
  have hm' : UniformAt ((N:ℝ)*K^4) m := h _ _ (by
    simpa only [mul_pow,← pow_mul,show 4*58 = 232 from rfl,mul_assoc] using hmil)
  obtain ⟨hf,heq,hu⟩ := hm' B P q r d D π hc b t W ⟨H⟩ hpos htr hp (D.reciprocalSign hc H b hpos) hd
    ⟨hr.trans hk,hq.trans hk,hcard.trans hk,hd'.trans hk,ht.trans hk,hi,he⟩ (hl.mono hk)
  exact ⟨hf,heq,D.stabilizer_eq m b hu.1,D.homeomorphic m b hu⟩

end ZilberPink.Energy.Characters.Family
