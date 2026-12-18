import ZilberPink.LowFlagSystems
import ZilberPink.PrecisionComparison

/-!
# Construction of the flag tests in the precision comparison

A fixed polynomial expression must recover the frame in the graph
coordinates. At the samples it must give flags in the indicated
arithmetic orbit closure. Neither the gap nor the existence of
suitable graphs follows from this construction.
-/

namespace ZilberPink.Coordinates.Variation

open Filter Precision Tensor
open scoped Topology

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ}
  {M : ProjectiveModel X n} {V : Variation M r} {I : Type} {Z Y : Subvariety X}

theorem MarkedGraph.detectsFlag_of_system (q : V.MarkedGraph Y) (c : Vec q.t → I → ℂ)
    (S : Fin r × Fin r → MvPolynomial I ℤ) {Q : Matrix (Fin r) (Fin r) ℚ} {B : Mat r}
    {hB : Polarized V.weight V.label Q B} (F : FlagSystem hB (V.data.a Z))
    (he : ∀ᶠ t in 𝓝 0, frameValue S (c t) = q.flagFrame t) :
    q.DetectsFlag Z c (F.pullback S) := by
  have ha : ∀ i j, AnalyticAt ℂ (fun t => q.flagFrame t i j) 0 :=
    analytic_mul_frame (analytic_inverse_frame q.marking (by simp [q.identity]))
      (fun i j => (q.frame.analytic i j).comp_of_eq q.holomorphic q.center)
  have hd : (q.flagFrame 0).det ≠ 0 := by
    simpa [flagFrame, q.identity, q.center] using q.frame.flags.self_of_nhds.1
  refine ⟨_, rational_pointGroup _ _ _ hB.basis, F.D, ?_⟩
  filter_upwards [he, (analytic_det_frame ha).continuousAt.eventually_ne hd] with t ht hi h
  apply (F.test _ hi).mpr
  rw [← ht]
  exact (F.eval_pullback S (c t)).mp h

/-- Construct the three flag-test fields of `PrecisionInput`.
The rank at the reference frame is an upper bound for the rank
on its orbit. An extra-special sample need not be a reference
frame if its flag already lies on the indicated closure. -/
theorem precision_tests_of_pointBasisHeight (V : Variation M r) :
    ∀ {Q : ℕ → Matrix (Fin r) (Fin r) ℚ} {B : ℕ → Mat r}
      (hB : ∀ i, Polarized V.weight V.label (Q i) (B i))
      {l : Filter ℕ} {u : ℕ → ℕ} {Y Z : ℕ → Subvariety X}
      (q : ∀ i, V.MarkedGraph (Y i)) (I : Type)
      (c : ∀ i, Vec (q i).t → I → ℂ) (S : Fin r × Fin r → MvPolynomial I ℤ) (x : ℕ → I → ℂ),
      Tendsto u l atTop → (∀ᶠ i in l, pointBasisHeight V.weight V.label (B i) ≤ u i) →
      (∀ᶠ i in l, Filtered.rank (parabolicSpace V.label (B i))
        (lieSpace (rational_pointGroup V.weight V.label (B i) (hB i).basis)) ≤ V.data.a (Z i)) →
      (∀ᶠ i in l, frameValue S (x i) ∈
        arithmeticFrameClosure (orbitFrames V.label (pointGroup V.weight V.label (B i)) (B i))) →
      (∀ᶠ i in l, ∀ᶠ t in 𝓝 0, frameValue S (c i t) = (q i).flagFrame t) →
        ∃ E : ℕ → Finset (MvPolynomial I ℂ), LowHeightList l u E ∧
          (∀ᶠ i in l, ∀ e ∈ E i, MvPolynomial.eval (x i) e = 0) ∧
          ∀ᶠ i in l, (q i).DetectsFlag (Z i) (c i) (E i) := by
  intro Q B hB l u Y Z q I c S x hu hb hr hx he
  obtain ⟨F, hF⟩ := low_flagSystems V.weight V.label hB (fun i => V.data.a (Z i)) hu hb
  refine ⟨fun i => (F i).pullback S, hF I S, ?_, ?_⟩
  · filter_upwards [hr, hx] with i hi hxi
    exact ((F i).eval_pullback S (x i)).mpr ((F i).vanishes hi hxi)
  · exact he.mono fun i hi => (q i).detectsFlag_of_system (c i) S (F i) hi

theorem low_precision_flag_tests (V : Variation M r) :
    ∃ m k : ℕ, ∀ {Q : ℕ → Matrix (Fin r) (Fin r) ℚ} {B : ℕ → Mat r}
      (hB : ∀ i, Polarized V.weight V.label (Q i) (B i))
      {l : Filter ℕ} {u : ℕ → ℕ} {Y Z : ℕ → Subvariety X}
      (q : ∀ i, V.MarkedGraph (Y i)) (I : Type)
      (c : ∀ i, Vec (q i).t → I → ℂ) (S : Fin r × Fin r → MvPolynomial I ℤ) (x : ℕ → I → ℂ),
      Tendsto u l atTop → (∀ᶠ i in l, basisHeight V.weight V.label (B i) m k ≤ u i) →
      (∀ᶠ i in l, Filtered.rank (parabolicSpace V.label (B i))
        (lieSpace (rational_pointGroup V.weight V.label (B i) (hB i).basis)) ≤ V.data.a (Z i)) →
      (∀ᶠ i in l, frameValue S (x i) ∈
        arithmeticFrameClosure (orbitFrames V.label (pointGroup V.weight V.label (B i)) (B i))) →
      (∀ᶠ i in l, ∀ᶠ t in 𝓝 0, frameValue S (c i t) = (q i).flagFrame t) →
        ∃ E : ℕ → Finset (MvPolynomial I ℂ), LowHeightList l u E ∧
          (∀ᶠ i in l, ∀ e ∈ E i, MvPolynomial.eval (x i) e = 0) ∧
          ∀ᶠ i in l, (q i).DetectsFlag (Z i) (c i) (E i) := by
  let t := basisFormats r (MatrixWords.characterDegree V.weight V.label)
  exact ⟨t.1, t.2, precision_tests_of_pointBasisHeight V⟩

end ZilberPink.Coordinates.Variation
