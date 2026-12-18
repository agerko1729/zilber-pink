import ZilberPink.GapDirections
import ZilberPink.HeightMinor
import ZilberPink.PolynomialSampling

/-!
# Correcting sampled graph directions (§8.2)

Rows of a linear system are either gradients of low equations
at the new point or algebraic one-forms vanishing on the old
directions. A gap on low polynomials at the new point suffices
for the inverse-minor estimate. The comparison theorem supplying
such a point on the graph is not proved here.
-/

namespace ZilberPink.Precision

open Filter MvPolynomial

variable {I J S T : Type} [Fintype I] [Fintype J] [Fintype S] [Fintype T] [DecidableEq T]
variable {u : ℕ → ℕ} {g : ℝ}

/-- A negligible low test at these points vanishes eventually. -/
def Gap (l : Filter ℕ) (u : ℕ → ℕ) (g : ℝ) (z : ℕ → I → ℂ) : Prop :=
  ∀ f : ℕ → MvPolynomial I ℂ, LowHeight l u f →
    Negligible l u g (fun n => eval (z n) (f n)) → ∀ᶠ n in l, eval (z n) (f n) = 0

/-- Simultaneous bounds for all tests and all the chosen velocities. -/
structure Samples (l : Filter ℕ) (u : ℕ → ℕ) (g : ℝ)
    (x : ℕ → I → ℂ) (v : ℕ → Matrix I T ℂ) : Prop where
  point : ∀ i, Moderate l u g (fun n => x n i)
  velocity : ∀ i j, Moderate l u g (fun n => v n i j)
  small : ∀ f : ℕ → MvPolynomial I ℂ, LowHeight l u f →
    Negligible l u g (fun n => eval (x n) (f n)) →
    ∀ a, Negligible l u g (fun n => polyDiff (f n) (x n) ((v n).col a))

theorem exists_graph_samples {l : Filter ℕ} {C s : ℕ} {p : ℕ → Sampling.CubeMap I s}
    (hu : 0 ≤ g ∧ Tendsto u l atTop) (hg : ((5 * (2 + Fintype.card I) : ℕ) : ℝ) ≤ g)
    (hC : ((C + 1 : ℕ) : ℝ) ≤ g) (hp : ∀ᶠ n in l, (p n).R ≤ Real.exp ((u n : ℝ) ^ C)) :
    ∃ w : ℕ → Fin (s + 1) → ℝ, (∀ n, w n ∈ Sampling.cube (s + 1)) ∧
      Samples l u g (fun n => (p n).z (w n)) (fun n i a => (p n).v a (w n) i) := by
  obtain ⟨w, hw, hs⟩ := Sampling.CubeMap.exists_samples hu hg hC hp
  have hC' : (C : ℝ) ≤ g := (Nat.cast_le.mpr (Nat.le_succ C)).trans hC
  refine ⟨w, hw, ?_, ?_, hs⟩
  · exact fun i => moderate_of_exp hu.2 hC' (hp.mono fun n hn => ((p n).zbound _ (hw n) i).trans hn)
  · exact fun i a => moderate_of_exp hu.2 hC'
      (hp.mono fun n hn => ((p n).vbound a _ (hw n) i).trans hn)

variable {L : Ultrafilter ℕ} {F : ℕ → Matrix J I (MvPolynomial I ℂ)} {x z : ℕ → I → ℂ}
  {v : ℕ → Matrix I T ℂ} {P : ℕ → Matrix S I ℂ} {Q : ℕ → Matrix T S ℂ}

noncomputable def systemAt (F : ℕ → Matrix J I (MvPolynomial I ℂ)) (z : ℕ → I → ℂ)
    (n : ℕ) : Matrix J I ℂ := (F n).map (eval (z n))

theorem Gap.minors (h : Gap L u g z) (hu : Tendsto u (L : Filter ℕ) atTop)
    (hF : LowMatrix L u F) : MinorCorrection.FixedMinorGap L u g (systemAt F z) := by
  intro k _ row col hn
  let A := fun n => (F n).submatrix row col
  have ha : LowMatrix L u A := hF.submatrix (fun _ => row) (fun _ => col)
  have he (n) : eval (z n) (A n).det = ((systemAt F z n).submatrix row col).det :=
    (eval (z n)).map_det (A n)
  have hv := h _ (ha.det hu)
  simp only [he] at hv
  exact hv hn

/-- Each row kills the original velocities or differentiates
an equation vanishing at the new points. -/
def SampleRows (L : Ultrafilter ℕ) (u : ℕ → ℕ) (F : ℕ → Matrix J I (MvPolynomial I ℂ))
    (x z : ℕ → I → ℂ) (v : ℕ → Matrix I T ℂ) : Prop :=
  ∀ i, (∀ᶠ n in (L : Filter ℕ), ∀ a, (systemAt F x n * v n) i a = 0) ∨
    ∃ f, LowHeight L u f ∧ ∀ᶠ n in (L : Filter ℕ),
      eval (z n) (f n) = 0 ∧ ∀ j, F n i j = pderiv j (f n)

omit [Fintype J] [Fintype T] [DecidableEq T] in
theorem Samples.residual (hs : Samples L u g x v) (hu : 0 ≤ g ∧ Tendsto u (L : Filter ℕ) atTop)
    (hd : ∀ i, Negligible L u g (fun n => x n i - z n i))
    (hr : SampleRows L u F x z v) (i : J) (a : T) :
    Negligible L u g (fun n => (systemAt F x n * v n) i a) := by
  rcases hr i with hz | ⟨f, hf, he⟩
  · exact (negligible_zero L u g).congr (hz.mono fun _ hn => (hn a).symm)
  have hv : Negligible L u g (fun n => eval (x n) (f n)) :=
    (hf.eval hu hs.point hd).2.congr (he.mono fun n hn => by simp only [hn.1, sub_zero])
  apply (hs.small f hf hv a).congr
  filter_upwards [he] with n hn
  simp only [systemAt, Matrix.mul_apply, Matrix.map_apply, polyDiff, Matrix.col_apply, hn.2]

/-- Exact solutions in the given affine coordinates. No choice
of rank, rows, columns or inverse minor is an input. -/
theorem Samples.correct (hs : Samples L u g x v) (hu : 0 ≤ g ∧ Tendsto u (L : Filter ℕ) atTop)
    (hd : ∀ i, Negligible L u g (fun n => x n i - z n i)) (hz : Gap L u g z)
    (hF : LowMatrix L u F) (hr : SampleRows L u F x z v)
    (hP : ∀ i j, Moderate L u g (fun n => P n i j))
    (hQ : ∀ i j, Moderate L u g (fun n => Q n i j))
    (hinv : ∀ᶠ n in (L : Filter ℕ), Q n * (P n * v n) = 1) :
    ∃ W : ℕ → Matrix I T ℂ, (∀ n, systemAt F z n * W n = 0) ∧
      (∀ i a, Negligible L u g (fun n => W n i a - v n i a)) ∧
      ∀ᶠ n in (L : Filter ℕ), LinearIndependent ℂ (P n * W n).col := by
  have ha (i j) : Moderate L u g (fun n => systemAt F x n i j) ∧
      Negligible L u g (fun n => (systemAt F x n - systemAt F z n) i j) :=
    (hF.entry i j).eval hu hs.point hd
  have hm (i j) : Moderate L u g (fun n => systemAt F z n i j) := by
    simpa only [Matrix.sub_apply, sub_sub_cancel] using
      Moderate.sub hu (ha i j).1 (ha i j).2.moderate
  refine MinorCorrection.exists_exact_columns_of_gap hu hm (hz.minors hu.2 hF) ?_ hP hQ hinv
  intro i a
  have he := negligible_matMul_left hu (A := fun n => systemAt F x n - systemAt F z n)
    (fun i j => (ha i j).2) hs.velocity i a
  simpa only [Matrix.sub_mul, Matrix.sub_apply, sub_sub_cancel] using
    Negligible.sub hu (hs.residual hu hd hr i a) he

end ZilberPink.Precision
