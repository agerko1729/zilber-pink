import ZilberPink.EnergyPathEndpoint
import ZilberPink.EnergyPathSchreier

/-!
# Finite continuation of a marked sheet

Suppose a second covering has only finitely many reachable
points over the basepoint. Apply the energy criterion to
short stabilizer words in its monodromy action.
-/

namespace ZilberPink.PathCover

open Energy Energy.Hermitian Energy.Cut Set MeasureTheory

variable {P : Finset ℂ} {w : punctured P} {t : ℝ}
  (H : PuncturedLine (puncturedCover P w) P (point w) t)
  {Ω : Type*} [TopologicalSpace Ω] [T2Space Ω] [MeasurableSpace Ω] [BorelSpace Ω]
  {π : Ω → punctured P} (hc : IsCoveringMap π) (u : π ⁻¹' {w})
  {μ ν : Measure Ω} {e : Ω → ℝ} {c : Constants} {b : Parameters} {d : ℕ} {T M L : ℝ}

theorem finite_reachedFiber (hM : 0 < M)
    (ha : (PlaneAtlas.ofCovering (isOpen_punctured P) hc).EuclideanArea μ)
    (he : (PlaneAtlas.ofCovering (isOpen_punctured P) hc).Regular e) (hp : ∀ x, 0 < e x)
    (hd : (PlaneAtlas.ofCovering (isOpen_punctured P) hc).GradientBound μ e (fun z => M * H.cuspScale.uniformDensity z))
    (hf : (PlaneAtlas.ofCovering (isOpen_punctured P) hc).WeakFlux e ν)
    (hcount : (PlaneAtlas.ofCovering (isOpen_punctured P) hc).LowFibers e
      (Cutoff.depthRegion P H.cuspScale.ε H.cuspScale.R (2*T)) (2*T) d)
    (hdegree : (d:ℝ) ≤ b.d) (hP : (P.card:ℝ) + 1 = b.p) (hT : T = c.multiplier*b.X)
    (hL : ∀ x, |deriv (Cutoff.energy T) x| ≤ L)
    (hu : max (M * (2 * Real.pi)) (2 * (M^2 * (160 * P.card)) * L) ≤ c.upper)
    (hr : (16:ℝ)*8 = c.step) (hstart : e u.val = b.E)
    (ht : 1+t+Real.log (P.card+1) ≤ b.K) (hm : 7200000*(M+1)+2 ≤ c.count)
    {Y : Type*} [TopologicalSpace Y] {f : Ω → Y} {σ : Y → punctured P}
    (hf' : Continuous f) (hσ : IsCoveringMap σ) (hcomm : ∀ x, σ (f x) = π x)
    (hi : {x | f x = f u.val ∧ e x ≤ 2*T}.Subsingleton)
    (hfin : (reachedFiber σ (f u.val)).Finite) (hcard : ((reachedFiber σ (f u.val)).ncard:ℝ) ≤ b.d) :
    (reachedFiber π u.val).Finite ∧ (reachedFiber π u.val).ncard ≤ (reachedFiber σ (f u.val)).ncard := by
  obtain ⟨A,hA⟩ := H.axis
  obtain ⟨S,hS⟩ := hA.generators H.base H.deck
  have hinv (g) (hg : g ∈ alphabet S) : g⁻¹ ∈ alphabet S := by
    rcases hg with h | ⟨h,hh,rfl⟩
    · exact Or.inr ⟨g,h,rfl⟩
    rw [inv_inv]
    exact Or.inl hh
  let y : σ ⁻¹' {w} := ⟨f u.val,(hcomm _).trans u.2⟩
  refine finite_reachedFiber_of_short hc hσ u y hS.alphabet_generates hinv hfin fun v hv hlen hy => ?_
  have h₁ : (v.length : ℝ) ≤ 2 * ((reachedFiber σ y.val).ncard : ℝ) := by exact_mod_cast hlen.le
  have h₂ : (v.length : ℝ) ≤ 2 * b.d := h₁.trans (mul_le_mul_of_nonneg_left hcard (by norm_num))
  have hn : 3*wordCost P.card v.length t M+2 ≤ c.count*b.d*b.p*b.K :=
    (wordCost_short H.scale hM.le (by linarith) h₂ ht).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hm (zero_le_one.trans b.hd)) (zero_le_one.trans b.hp)) (zero_le_one.trans b.hK))
  have hl : f u.val = f (hc.monodromy v.prod.toPath u).val :=
    ((monodromy_natural hc hσ hf' hcomm v.prod.toPath u).trans (congrArg Subtype.val hy)).symm
  exact word_endpoint_eq H hS v hv hc u hM ha he hp hd hf hcount hdegree hP hT hL hu hr hstart hn hl hi

end ZilberPink.PathCover
