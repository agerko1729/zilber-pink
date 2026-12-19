import ZilberPink.DiskObstructionTest
import ZilberPink.DiskObstructionStep

/-!
# A uniform power gain at independent moderate centers

The universal quantification over equations and degrees is inside the eventual assertion.
-/

namespace ZilberPink.Precision.DiskObstruction

open Polynomial
noncomputable section

open Filter Coordinates
open scoped Topology
variable {n : ℕ} {L : Ultrafilter ℕ} {u : ℕ → ℕ} {g κ : ℝ} {x : ℕ → Vec n}

private theorem exponents {m : ℕ} (hm : 0 < m) {r κ δ : ℝ} (hr : r < κ) (hd : 0 < δ) :
    ∃ η : ℝ, 0 < η ∧ η*16 ≤ δ ∧ r + η*16 ≤ κ ∧ η*8*m ≤ 1 := by
  have h : 0 < min (δ/16) (min ((κ-r)/16) (1/(8*(m:ℝ)))) := by positivity
  obtain ⟨η,he,hη⟩ := exists_between h
  rcases lt_min_iff.mp hη with ⟨hd,h⟩
  rcases lt_min_iff.mp h with ⟨hr,hm'⟩
  exact ⟨η,he,by linarith,by linarith,by rw [mul_assoc]; exact (le_div_iff₀ (by positivity)).mp hm'.le⟩

theorem exists_threshold (hu : 0 ≤ g ∧ Tendsto u (L : Filter ℕ) atTop)
    (hm : ∀ i, Moderate L u g (fun a => x a i)) (hi : IndependentResidue L u g x) (hk : g < κ) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ a in (L : Filter ℕ), ∀ H : ℝ, (u a:ℝ)^κ ≤ H →
      Obstruction (x a) H ((u a:ℝ)^η) (H / (u a:ℝ)^η) := by
  have hκ := hu.1.trans_lt hk
  induction n with
  | zero =>
    refine ⟨κ,hκ,?_⟩
    filter_upwards [(tendsto_fineScale hu.2 hκ).eventually (eventually_ge_atTop 2)] with a ha H hH
    exact obstruction_zero (ha.trans hH) (div_nonneg (by linarith [ha.trans hH]) (by positivity))
  | succ n ih =>
    obtain ⟨δ,hδ,hprev⟩ := ih (x:=fun a => Fin.tail (x a)) (fun i => hm i.succ) (hi.select (Fin.succEmb n))
    obtain ⟨r,hr,hrκ⟩ := exists_between hk
    obtain ⟨m,hm',hlo⟩ := low_degrees hu hm hi hr
    obtain ⟨η,he,he₁,he₂,he₃⟩ := exponents hm' hrκ hδ
    refine ⟨η,he,?_⟩
    have hx := eventually_all.mpr (fun i => hm i r hr)
    have hA := (tendsto_fineScale hu.2 he).eventually (eventually_ge_atTop (max 128 (8*((n:ℝ)+1))))
    filter_upwards [hprev,hlo,hx,hA,hu.2.eventually (eventually_ge_atTop 1)] with a hprev hlo hx hA ha H hH
    let v := (u a:ℝ)
    let A := v^η
    let B := H/A^16
    have hv : 1 ≤ v := Nat.one_le_cast.mpr ha
    have hv' : 0 < v := by linarith
    have hAp : 0 < A := Real.rpow_pos_of_pos hv' _
    have hAn (k : ℕ) : A^k = v^(η*k) := (Real.rpow_mul_natCast hv'.le η k).symm
    have h₁ : A^16 ≤ v^δ := by
      rw [hAn]
      exact Real.rpow_le_rpow_of_exponent_le hv (by simpa using he₁)
    have h₂ : v^r ≤ B := by
      refine (le_div_iff₀ (pow_pos hAp 16)).mpr (le_trans ?_ hH)
      rw [hAn,← Real.rpow_add hv']
      exact Real.rpow_le_rpow_of_exponent_le hv (by simpa using he₂)
    have h₃ : (A^8)^m ≤ v := by
      rw [hAn,← Real.rpow_mul_natCast hv'.le]
      simpa using Real.rpow_le_rpow_of_exponent_le hv he₃
    have hB : 1 ≤ B := (Real.one_le_rpow hv (hu.1.trans hr.le)).trans h₂
    have hT i := (hx i).trans (Real.exp_le_exp.mpr h₂)
    have hD : B*A^16 = H := div_mul_cancel₀ _ (pow_ne_zero _ hAp.ne')
    have hD' : B*A^15 = H/A := (eq_div_iff hAp.ne').mpr (by rw [mul_assoc,← pow_succ]; exact hD)
    obtain ⟨hA₁,hA₂⟩ := max_le_iff.mp hA
    change Obstruction (x a) H A (H/A)
    rw [← hD',← hD]
    refine obstruction_step hA₁ hB hA₂ hT (fun f hf hd hg => (hlo A hA₁ h₃ f hf hd hg _).trans h₂) ?_
    rw [hD]
    exact (hprev H hH).mono h₁ (div_le_div_of_nonneg_left ((Real.rpow_pos_of_pos hv' _).le.trans hH)
      (pow_pos hAp _) h₁)

end
end ZilberPink.Precision.DiskObstruction
