import ZilberPink.AASNearby
import ZilberPink.AASBounds

/-!
# Exact equations on a nearby tuple

Independent coordinates are left unchanged. For each remaining
coordinate solve its own polynomial equation over that tuple.
-/

namespace ZilberPink.Precision

open Filter Coordinates MvPolynomial
noncomputable section

variable {n d : ℕ} {L : Ultrafilter ℕ} {u : ℕ → ℕ} {g : ℝ}

theorem IndependentResidue.correct {x : ℕ → Vec d} (hi : IndependentResidue L u g x)
    (hu : 0 ≤ g ∧ Tendsto u (L : Filter ℕ) atTop) {z : ℕ → ℂ} {f : ℕ → MvPolynomial (Fin (d+1)) ℂ}
    (hf : LowHeight L u f) (hn : ∀ᶠ a in (L : Filter ℕ), f a ≠ 0)
    (he : Negligible L u g (fun a => eval (Fin.cons (z a) (x a)) (f a))) :
    ∃ w : ℕ → ℂ, Negligible L u g (fun a => z a - w a) ∧
      ∀ᶠ a in (L : Filter ℕ), (specializeHead (f a) (x a)).IsRoot (w a) := by
  let p := fun a => specializeHead (f a) (x a)
  have hd : Subpower L (fun a => (p a).natDegree) u := by
    intro k
    filter_upwards [hf.degree k] with a ha
    refine le_trans (Nat.pow_le_pow_left ?_ k) ha
    apply Polynomial.natDegree_map_le.trans
    rw [natDegree_finSuccEquiv]
    exact degreeOf_le_totalDegree _ _
  have hl : ¬ Negligible L u g (fun a => (p a).leadingCoeff) := by
    apply (not_negligible_iff_inv hu).mpr
    refine ⟨(hi.specialize_ne hf hn).mono (fun a ha => Polynomial.leadingCoeff_ne_zero.mpr ha),?_⟩
    have ht := hi.inverse (hf.split (fun a => (p a).natDegree))
    simpa only [p,specializeHead,← Polynomial.coeff_natDegree,Polynomial.coeff_map] using ht
  exact exists_nearby_roots hu hd hl (he.congr (.of_forall fun a => eval_eq_eval_mv_eval' _ _ _))

theorem exists_corrected_tuple (hu : 0 ≤ g ∧ Tendsto u (L : Filter ℕ) atTop) (x : ℕ → Vec n) :
    ∃ (d : ℕ) (j : Fin d ↪ Fin n) (y : ℕ → Vec n), IndependentResidue L u g (fun a => y a ∘ j) ∧
      (∀ i, Negligible L u g (fun a => x a i - y a i)) ∧
      ∀ i ∉ Set.range j, ∃ f : ℕ → MvPolynomial (Fin (d+1)) ℂ, LowHeight L u f ∧
        ∀ᶠ a in (L : Filter ℕ), specializeHead (f a) (y a ∘ j) ≠ 0 ∧
          eval (Fin.cons (y a i) (y a ∘ j)) (f a) = 0 := by
  classical
  obtain ⟨d,j,hj,he⟩ := exists_independent_residue hu x
  have h (i : Fin n) : ∃ w : ℕ → ℂ, Negligible L u g (fun a => x a i - w a) ∧
      (i ∈ Set.range j → ∀ a, w a = x a i) ∧
      (i ∉ Set.range j → ∃ f : ℕ → MvPolynomial (Fin (d+1)) ℂ, LowHeight L u f ∧
        ∀ᶠ a in (L : Filter ℕ), specializeHead (f a) (x a ∘ j) ≠ 0 ∧
          eval (Fin.cons (w a) (x a ∘ j)) (f a) = 0) := by
    by_cases ha : i ∈ Set.range j
    · exact ⟨fun a => x a i,by simpa using negligible_zero L u g,fun _ _ => rfl,fun h => (h ha).elim⟩
    obtain ⟨f,hf,hn,hv⟩ := he i ha
    obtain ⟨w,hw,hh⟩ := hj.correct hu hf hn hv
    refine ⟨w,hw,fun h => (ha h).elim,fun _ => ⟨f,hf,?_⟩⟩
    filter_upwards [hj.specialize_ne hf hn,hh] with a ha hh
    exact ⟨ha,(eval_eq_eval_mv_eval' _ _ _).trans hh⟩
  choose w hw h₁ h₂ using h
  let y := fun a i => w i a
  have hy (a) : y a ∘ j = x a ∘ j := funext fun k => h₁ (j k) ⟨k,rfl⟩ a
  refine ⟨d,j,y,by simpa only [hy] using hj,hw,?_⟩
  simpa only [hy] using h₂

end
end ZilberPink.Precision
