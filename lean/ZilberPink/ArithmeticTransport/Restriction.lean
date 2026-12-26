import ZilberPink.ArithmeticTransport.Exceptional
import ZilberPink.ArithmeticTransport.Specialization
import ZilberPink.MotionRestrictionExceptional

/-!
# A finite list for each exceptional puncture configuration

Finite orbit of the whole trace is preserved and reflected by nonconstant
regular maps between complex punctured lines. Enlarging the puncture set
lets its cardinality bound the ranks in the universal test.
-/

namespace ZilberPink.RiemannCover
open Set Function PathCover Coordinates AffineLine Arithmetic
open private complex_power from ZilberPink.TraceCorrespondence.Transfer
noncomputable section
variable {P Q : Finset ℂ} {r : ℕ}

private theorem fixes_trace {V : Variation (model P) r} {x : punctured P} (h : FullOrbit V (mark x)) :
    ∃ S : Finset ℂ, ∀ σ : ℂ ≃+* ℂ, (∀ z ∈ S, σ z = z) →
      ∃ τ : baseAut x, τ.val = σ ∧ ∀ a, character V x (profiniteAction x τ a) = character V x a := by
  obtain ⟨s, hs⟩ := uniform_parameters (mark x) r
  refine ⟨insert x.val P ∪ s, fun σ hσ => ?_⟩
  let τ : baseAut x := ⟨σ, baseAut_of_fixing fun _ hz => hσ _ (Finset.mem_union_left _ hz)⟩
  refine ⟨τ, rfl, fun a => ?_⟩
  have he := hs τ (fun _ hz => hσ _ (Finset.mem_union_right _ hz)) r le_rfl V h ((planeEquiv (mark x)).symm a)
  change character V x (profiniteAction x τ (planeEquiv (mark x) ((planeEquiv (mark x)).symm a))) = _ at he
  rwa [MulEquiv.apply_symm_apply] at he

private theorem PlaneFunction.finite_coeffs (F : PlaneFunction P Q) :
    ∃ S : Finset ℂ, ∀ σ : ℂ ≃+* ℂ, (∀ z ∈ S, σ z = z) → F.Fixed σ := by
  let s (p : Polynomial ℂ) := p.support.image p.coeff
  have he (p : Polynomial ℂ) (σ : ℂ ≃+* ℂ) (h : ∀ z ∈ s p, σ z = z) (z : ℂ) :
      p.eval (σ z) = σ (p.eval z) := by
    simp only [Polynomial.eval_eq_sum, Polynomial.sum_def, map_sum, map_mul, map_pow]
    exact Finset.sum_congr rfl fun i hi => by rw [h _ (Finset.mem_image_of_mem _ hi)]
  exact ⟨s F.a ∪ s F.b, fun σ h =>
    ⟨he _ σ (fun _ ht => h _ (Finset.mem_union_left _ ht)), he _ σ (fun _ ht => h _ (Finset.mem_union_right _ ht))⟩⟩

theorem PlaneFunction.full_substitution_iff (F : PlaneFunction P Q) (V : Variation (model Q) r)
    (hd : DenseRange F.substitution.onModel) (x : punctured P) :
    FullOrbit (V.pullback F.substitution.regular) (mark x) ↔ FullOrbit V (mark (F.map x)) := by
  obtain ⟨A, hA⟩ := F.finite_coeffs
  constructor
  · intro h
    obtain ⟨B, hB⟩ := fixes_trace h
    obtain ⟨k, hk, hl⟩ := F.powers_lift x hd
    apply complex_power V _ hk
    apply finite_of_parameters (F.map x) _ (A ∪ B)
    intro τ hτ a
    obtain ⟨σ, he, hh⟩ := hB τ.val fun _ hz => hτ _ (Finset.mem_union_right _ hz)
    have hf := hA σ.val (he.symm ▸ (fun _ hz => hτ _ (Finset.mem_union_left _ hz)))
    obtain ⟨b, hb⟩ := hl a
    rw [F.pull_character] at hh
    change character V (F.map x) (profiniteAction (F.map x) τ a ^ k) = character V (F.map x) (a^k)
    rw [←map_pow,←hb,←F.natural σ τ he hf]
    exact hh b
  intro h
  obtain ⟨B, hB⟩ := fixes_trace h
  apply complex_power _ _ Nat.zero_lt_one
  apply finite_of_parameters x _ (A ∪ B)
  intro σ hσ a
  obtain ⟨τ, he, hh⟩ := hB σ.val fun _ hz => hσ _ (Finset.mem_union_right _ hz)
  have hf := hA σ.val fun _ hz => hσ _ (Finset.mem_union_left _ hz)
  simp only [pow_one, F.pull_character, comp_apply]
  change character V (F.map x) (F.completed x (profiniteAction x σ a)) = character V (F.map x) (F.completed x a)
  rw [F.natural σ τ he.symm hf, hh]

theorem full_pullback_iff {f : Space P → Space Q} (hf : (model P).RegularInCharts (model Q) f)
    (V : Variation (model Q) r) (x : Space P) (y : Space Q) (hn : ∃ u v, f u ≠ f v) :
    FullOrbit (V.pullback hf) x ↔ FullOrbit V y := by
  obtain ⟨e, he⟩ := Fuchsian.LineSubstitution.exists_of_regular hf
  let F : PlaneFunction P Q := ⟨e.num, e.den, e.nonzero, e.values⟩
  have hF : F.substitution.onModel = f := funext fun z => coord_injective (he z)
  subst f
  let z := mark (F.map (planePoint x))
  exact (F.full_substitution_iff V (F.substitution.dense_of_nonconstant hn) (planePoint x)).trans
    ⟨finite_complex_change V z y, finite_complex_change V y z⟩

open DirectImage

theorem full_of_push {f : Space P → Space Q} (hf : (model P).RegularInCharts (model Q) f)
    {n : ℕ} (C : Charts hf n) (V : Variation (model P) r) (x : Space P) (y : Space Q)
    (hn : ∃ u v, f u ≠ f v) (hv : FullOrbit (C.push V) y) : FullOrbit V x := by
  let W := (C.push V).pullback hf
  have hw := (full_pullback_iff hf (C.push V) x y hn).mpr hv
  let A := insertAt (r := r) (K := ℚ_[2]) (C.mark x)
  refine finite_traceOrbit_submatrix _ (W.dyadicPi x) (V.dyadicPi x)
    (W.dyadicPi_separates x (smooth P)) (Matrix.toLin' A) (insertAt_injective _) ?_ hw
  intro g v
  change A.mulVec _ = Matrix.mulVec _ (A.mulVec v)
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, C.dyadic_mark V x g]
  change _ = ((W.dyadicPi x g) * A).mulVec v
  rw [show W = (C.push V).pullback hf from rfl, Variation.dyadicPi_pullback]
  rfl

end
end ZilberPink.RiemannCover

/-!
## Finite tests on each configuration suffice globally by adding punctures
-/

namespace ZilberPink.Coordinates
open Set AffineLine ClosedFamily RiemannCover TubeModel Fuchsian ScottMotion Arithmetic
noncomputable section

theorem FullOrbit.iff_restrict {P Q : Finset ℂ} (h : P ⊆ Q) {r : ℕ} (V : Variation (model P) r)
    (x : Space Q) (y : Space P) : FullOrbit (V.pullback (inclusion_regular h)) x ↔ FullOrbit V y := by
  let w := defaultMark (insert (coord x) Q)
  have hw : w.val ∉ insert (coord x) Q := w.property
  let z := ClosedFamily.mark (show PathCover.punctured Q from ⟨w.val, fun e => hw (Finset.mem_insert_of_mem e)⟩)
  have he : coord z ≠ coord x := fun e => hw (Finset.mem_insert.mpr (.inl e))
  exact full_pullback_iff (inclusion_regular h) V x y
    ⟨z, x,(AffineLine.inclusion_injective h).ne (ne_of_apply_ne coord he)⟩

/-- The rank bound uses enlargement of the configuration. Only the global
equivalence has this bound for variations of arbitrary rank. -/
theorem allFullOrbits_iff_finite_tests {y : Space Fricke.points} (hy : IsAlgebraic ℚ (planePoint y).val) :
    ∃ L : ∀ P : Finset ℂ, Finset (Σ n, Variation (model P) n),
      (∀ P U, U ∈ L P → U.1 ≤ P.card ∧ (U.1 = 6 ∨ 8 ≤ U.1) ∧
        U.2 ∈ PrimitiveMotion.systems P (defaultMark P) U.1 ∧
        SpinSquare.Permuted.Residual U.2 (defaultMark P)) ∧
      (AllFullOrbits ↔ ThreePointReturns hy ∧ ∀ P, ResidualConfiguration P → ¬ RankBound P 1 →
        ∀ U ∈ L P, FullOrbit U.2 (ClosedFamily.mark (defaultMark P))) := by
  classical
  choose M hM hm using fun P => finite_full_tests (defaultMark P)
  let L (P : Finset ℂ) := (Finset.range (P.card+1)).sigma (M P)
  refine ⟨L, ?_, ?_⟩
  · intro P U h
    obtain ⟨hn, hu⟩ := Finset.mem_sigma.mp h
    exact ⟨Nat.lt_succ_iff.mp (Finset.mem_range.mp hn), hM P _ U.2 hu⟩
  constructor
  · exact fun h => ⟨((allFullOrbits_iff hy).mp h).1, fun P _ _ U _ => h P U.1 U.2 _⟩
  rintro ⟨h, hf⟩ P r V x
  by_cases he : AlwaysExceptional P
  swap
  · exact full_off_exceptional h he V x
  let b := (Finset.range (r^2)).image (fun j : ℕ => (j : ℂ))
  obtain ⟨Q, hQ, ht, hs⟩ := residual_cofinal ⟨P, he⟩ (P ∪ b)
  have hb : b.card = r^2 := by
    unfold b
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
  have hPQ : P ⊆ Q := Finset.subset_union_left.trans hs
  let z := ClosedFamily.mark (defaultMark Q)
  let W := V.pullback (inclusion_regular hPQ)
  have hl : W.monodromyDimension z ≤ Q.card := calc
    _ ≤ Module.finrank ℂ (Mat r) := Submodule.finrank_le _
    _ = b.card := by simp [Mat, Module.finrank_matrix, pow_two, hb]
    _ ≤ Q.card := Finset.card_le_card (Finset.subset_union_right.trans hs)
  apply (FullOrbit.iff_restrict hPQ V z x).mp
  refine (hm Q h Q.card).mp ?_ r W hl z
  intro n hn U hu
  exact hf Q hQ ht ⟨n, U⟩ (Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hn), hu⟩)

end
end ZilberPink.Coordinates
