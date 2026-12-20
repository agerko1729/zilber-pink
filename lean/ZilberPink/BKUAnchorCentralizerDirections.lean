import ZilberPink.BKUAnchorCentralizerBound
import ZilberPink.BKUAnchorCentralizerOrbit
import ZilberPink.IntegralSpan

/-!
# Integral directions accounting for an arithmetic envelope gain

These endomorphisms have finite orbits on the smooth piece. They
are independent modulo both the flag stabilizer and the generic
Lie algebra of the piece. No bound on their size is asserted.
-/

namespace ZilberPink.Coordinates

open Set

private theorem integral_independentMod {r : ℕ} (R F : Submodule ℂ (Mat r))
    (hR : RationalSpace R) :
    ∃ n : ℕ, Filtered.rank F R = n ∧ independentMod n {v ∈ R | FixedSpan.Integral v} F := by
  obtain ⟨k, b, _, hb, hi⟩ := FixedSpan.integral_basis R hR
  let S := F.mkQ '' range b
  let n := Module.finrank ℂ (Submodule.span ℂ S)
  have he : Submodule.span ℂ S = R.map F.mkQ := by
    unfold S
    rw [← Submodule.map_span, hb]
  have hn : Filtered.rank F R = n := by
    have h := Filtered.map_add_kernel F.mkQ R
    rw [Submodule.ker_mkQ, ← he] at h
    unfold Filtered.rank n
    omega
  obtain ⟨c, hc, _, hl⟩ := Submodule.exists_fun_fin_finrank_span_eq ℂ S
  have h (i : Fin n) : ∃ j, F.mkQ (b j) = c i := by
    obtain ⟨_, ⟨j, rfl⟩, he'⟩ := hc i
    exact ⟨j, he'⟩
  choose j hj using h
  refine ⟨n, hn, fun i => b (j i), fun i => ⟨?_, hi (j i)⟩, ?_⟩
  · rw [← hb]
    exact Submodule.subset_span (mem_range_self (j i))
  intro a ha
  have hq : F.mkQ (∑ i, a i • b (j i)) = 0 := by
    rw [← LinearMap.mem_ker, Submodule.ker_mkQ]
    exact ha
  simp only [map_sum, map_smul, hj] at hq
  exact funext (Fintype.linearIndependent_iff.mp hl a hq)

namespace Variation

variable {B : ModelObj} {r : ℕ} (V : Variation B.M r) (hb : B.M.StableOverAlgebraics)
    {Y : Subvariety B.X} (y : (AnchorSpread.piece B Y).B.X)

/-- A positive gain forces at least that many integral
finite-orbit directions in the ambient generic Lie algebra. -/
theorem exists_finiteOrbit_envelope_directions :
    let P := AnchorSpread.piece B Y
    let W := V.pullback P.regular
    let z := P.val y
    let L := lieSpace (W.rational_genericGroup P.B.smooth y)
    let F := parabolicSpace V.label (V.H z z)
    ∃ n : ℕ, V.envelopeGain hb Y ≤ n ∧
      independentMod n {T ∈ lie (V.genericGroup z) |
        FixedSpan.Integral T ∧ W.endomorphisms.FiniteMonodromyOrbit y (EndHodge.pack T)}
        (↑(L ⊔ F) : Set (Mat r)) := by
  let P := AnchorSpread.piece B Y
  let W := V.pullback P.regular
  let z := P.val y
  let L := lieSpace (W.rational_genericGroup P.B.smooth y)
  let F := parabolicSpace V.label (V.H z z)
  let R := lieSpace (V.rational_genericGroup B.smooth z) ⊓ W.monodromyCentralizer y
  have hr : RationalSpace R := fun σ _ ht =>
    ⟨GradingLie.rational_lie (V.rational_genericGroup B.smooth z) σ _ ht.1,
      W.rational_monodromyCentralizer y σ _ ht.2⟩
  obtain ⟨n, hn, b, h, hi⟩ := integral_independentMod R (L ⊔ F) hr
  refine ⟨n, (V.envelopeGain_le_relative_centralizer hb y).trans_eq hn, b, ?_, hi⟩
  intro i
  exact ⟨(h i).1.1, (h i).2, (W.mem_monodromyCentralizer_iff y _).mp (h i).1.2⟩

end Variation
end ZilberPink.Coordinates
