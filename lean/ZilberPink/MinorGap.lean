import Mathlib.Order.Filter.Ultrafilter.Basic
import ZilberPink.LowHeight
import ZilberPink.ResidueMatrix

/-!
# Inverses of minors under negligible perturbations

A non-negligible determinant on an ultrafilter remains
non-negligible when moderate matrix entries change negligibly.
This controls the reciprocal determinant and the inverse matrix.
For matrices of low-height polynomials the entries may be
evaluated at two negligibly different points, and both lists
of selected indices may vary. A gap for the determinant is
a separate input.
-/

namespace ZilberPink.Precision

open Filter

variable {l : Filter ℕ} {u : ℕ → ℕ} {g : ℝ} {I : Type*}

theorem Moderate.select [Finite I] {f : I → ℕ → ℂ} (hf : ∀ i, Moderate l u g (f i))
    (idx : ℕ → I) : Moderate l u g (fun n => f (idx n) n) :=
  fun r hr => (eventually_all.mpr (fun i => hf i r hr)).mono (fun n hn => hn (idx n))

section Determinant

variable (hu : 0 ≤ g ∧ Tendsto u l atTop)
include hu

theorem negligible_prod_sub {a b : I → ℕ → ℂ} (s : Finset I)
    (ha : ∀ i ∈ s, Moderate l u g (a i)) (hd : ∀ i ∈ s, Negligible l u g (fun n => a i n - b i n)) :
    Negligible l u g (fun n => (∏ i ∈ s, a i n) - (∏ i ∈ s, b i n)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using negligible_zero l u g
  | @insert i s hi ih =>
    have ha' := fun j hj => ha j (Finset.mem_insert_of_mem hj)
    have hd' := fun j hj => hd j (Finset.mem_insert_of_mem hj)
    have ha₀ := ha i (Finset.mem_insert_self ..)
    have hd₀ := hd i (Finset.mem_insert_self ..)
    have hb₀ : Moderate l u g (b i) := by
      simpa only [sub_sub_cancel] using ha₀.sub hu hd₀.moderate
    have h := (hd₀.mul_moderate hu (Moderate.prod hu s ha')).add hu
      (hb₀.mul_negligible hu (ih ha' hd'))
    apply h.congr
    exact Eventually.of_forall (fun n => by simp only [Finset.prod_insert hi]; ring)

theorem negligible_det_sub [Fintype I] [DecidableEq I] {A B : ℕ → Matrix I I ℂ}
    (hA : ∀ i j, Moderate l u g (fun n => A n i j))
    (hdiff : ∀ i j, Negligible l u g (fun n => A n i j - B n i j)) :
    Negligible l u g (fun n => (A n).det - (B n).det) := by
  simp only [Matrix.det_apply', ← Finset.sum_sub_distrib, ← mul_sub]
  apply Negligible.sum hu Finset.univ
  intro σ _
  apply Moderate.mul_negligible hu (moderate_const hu _)
  exact negligible_prod_sub hu Finset.univ (fun i _ => hA (σ i) i) (fun i _ => hdiff (σ i) i)

end Determinant

variable {L : Ultrafilter ℕ}

/-- A zero-or-gap assertion on an eventually nonvanishing
sequence excludes negligibility. -/
theorem not_negligible_of_gap {x : ℕ → ℂ} (hn : ∀ᶠ n in (L : Filter ℕ), x n ≠ 0)
    (hgap : Negligible L u g x → ∀ᶠ n in (L : Filter ℕ), x n = 0) : ¬ Negligible L u g x := by
  intro hx
  obtain ⟨_, hne, he⟩ := (hn.and (hgap hx)).exists
  exact hne he

/-- For finitely many candidates, a gap for each fixed candidate
suffices even when the chosen index varies. -/
theorem not_negligible_of_selected_gap [Finite I] {f : I → ℕ → ℂ} (idx : ℕ → I)
    (hn : ∀ᶠ n in (L : Filter ℕ), f (idx n) n ≠ 0)
    (hgap : ∀ i, Negligible L u g (f i) → ∀ᶠ n in (L : Filter ℕ), f i n = 0) :
    ¬ Negligible L u g (fun n => f (idx n) n) := by
  obtain ⟨i, hi⟩ : ∃ i, ∀ᶠ n in (L : Filter ℕ), idx n = i := by
    apply Ultrafilter.eventually_exists_iff.mp
    exact Eventually.of_forall (fun n => ⟨idx n, rfl⟩)
  apply not_negligible_of_gap hn
  intro h
  have he := h.congr (y := f i) (hi.mono (fun n h => congrArg (fun j => f j n) h))
  filter_upwards [hi, hgap i he] with n hn hz
  rwa [hn]

/-- An ultrafilter separates a non-negligible minor from zero
at every exponent above the threshold. -/
theorem inverse_of_minor_gap [Fintype I] [DecidableEq I] {A B : ℕ → Matrix I I ℂ}
    (hu : 0 ≤ g ∧ Tendsto u (L : Filter ℕ) atTop)
    (hA : ∀ i j, Moderate L u g (fun n => A n i j))
    (hdiff : ∀ i j, Negligible L u g (fun n => A n i j - B n i j))
    (hgap : ¬ Negligible L u g (fun n => (A n).det)) :
    (∀ᶠ n in (L : Filter ℕ), (B n).det ≠ 0) ∧
      Moderate L u g (fun n => (B n).det⁻¹) ∧
      ∀ i j, Moderate L u g (fun n => (B n)⁻¹ i j) := by
  have hB (i j : I) : Moderate L u g (fun n => B n i j) := by
    simpa only [sub_sub_cancel] using (hA i j).sub hu (hdiff i j).moderate
  have hb : ¬ Negligible L u g (fun n => (B n).det) := by
    intro h
    apply hgap
    simpa only [sub_add_cancel] using (negligible_det_sub hu hA hdiff).add hu h
  obtain ⟨hn, hm⟩ := inv_of_not_negligible hb
  exact ⟨hn, hm, moderate_inv hu hB hm⟩

variable {J : Type*} {V : Type} {k : ℕ}

/-- A square submatrix after evaluation. The selected rows and
columns can depend on the index. -/
noncomputable def evalMinor (F : ℕ → Matrix I J (MvPolynomial V ℂ))
    (row : ℕ → Fin k → I) (col : ℕ → Fin k → J) (z : ℕ → V → ℂ) (n : ℕ) :
    Matrix (Fin k) (Fin k) ℂ :=
  ((F n).map (MvPolynomial.eval (z n))).submatrix (row n) (col n)

/-- Low arithmetic costs of the entries control the evaluation
error. A gap on the original determinants then gives moderate
inverse entries for the same selected minor at the new points. -/
theorem evalMinor_inverse [Finite I] [Finite J] [Fintype V]
    {F : ℕ → Matrix I J (MvPolynomial V ℂ)} {z w : ℕ → V → ℂ}
    (hu : 0 ≤ g ∧ Tendsto u (L : Filter ℕ) atTop)
    (hF : ∀ i j, LowHeight L u (fun n => F n i j))
    (hz : ∀ i, Moderate L u g (fun n => z n i))
    (hdiff : ∀ i, Negligible L u g (fun n => z n i - w n i))
    (row : ℕ → Fin k → I) (col : ℕ → Fin k → J)
    (hgap : ¬ Negligible L u g (fun n => (evalMinor F row col z n).det)) :
    (∀ᶠ n in (L : Filter ℕ), (evalMinor F row col w n).det ≠ 0) ∧
      Moderate L u g (fun n => (evalMinor F row col w n).det⁻¹) ∧
      ∀ i j, Moderate L u g (fun n => (evalMinor F row col w n)⁻¹ i j) := by
  have h (ij : I × J) := (hF ij.1 ij.2).eval hu hz hdiff
  refine inverse_of_minor_gap hu ?_ ?_ hgap
  · intro i j
    exact Moderate.select (fun ij => (h ij).1) (fun n => (row n i, col n j))
  · intro i j
    exact Negligible.select hu (fun ij => (h ij).2) (fun n => (row n i, col n j))

/-- It suffices to know the determinant gap for fixed row and
column choices and nonvanishing for the selected minor. -/
theorem evalMinor_inverse_of_gap [Finite I] [Finite J] [Fintype V]
    {F : ℕ → Matrix I J (MvPolynomial V ℂ)} {z w : ℕ → V → ℂ}
    (hu : 0 ≤ g ∧ Tendsto u (L : Filter ℕ) atTop)
    (hF : ∀ i j, LowHeight L u (fun n => F n i j))
    (hz : ∀ i, Moderate L u g (fun n => z n i))
    (hdiff : ∀ i, Negligible L u g (fun n => z n i - w n i))
    (row : ℕ → Fin k → I) (col : ℕ → Fin k → J)
    (hn : ∀ᶠ n in (L : Filter ℕ), (evalMinor F row col z n).det ≠ 0)
    (hgap : ∀ (a : Fin k → I) (b : Fin k → J),
      Negligible L u g (fun n => (evalMinor F (fun _ => a) (fun _ => b) z n).det) →
      ∀ᶠ n in (L : Filter ℕ), (evalMinor F (fun _ => a) (fun _ => b) z n).det = 0) :
    (∀ᶠ n in (L : Filter ℕ), (evalMinor F row col w n).det ≠ 0) ∧
      Moderate L u g (fun n => (evalMinor F row col w n).det⁻¹) ∧
      ∀ i j, Moderate L u g (fun n => (evalMinor F row col w n)⁻¹ i j) := by
  apply evalMinor_inverse hu hF hz hdiff row col
  let f (ab : (Fin k → I) × (Fin k → J)) n :=
    (evalMinor F (fun _ => ab.1) (fun _ => ab.2) z n).det
  exact not_negligible_of_selected_gap (f := f) (fun n => (row n, col n)) hn (fun ab => hgap ab.1 ab.2)

end ZilberPink.Precision
