import ZilberPink.RealSamplingMap

/-!
# Local persistence of complex and real polynomial zeros
-/

namespace ZilberPink.Precision.RealSampling

open Filter Coordinates MvPolynomial PrimeChart Separation Locus
open scoped Topology
noncomputable section

variable {n : ℕ} {L : Ultrafilter ℕ} {u : ℕ → ℕ} {x : ℕ → Vec n} {S : ℕ → Set (Vec n)}
variable {m : ℕ} {f : ℕ → Vec n → Vec m} {p : ℕ → JetRing m}

theorem polynomialMap_id (hu : Tendsto u (L : Filter ℕ) atTop) : PolynomialMap L u (fun _ => (id : Vec n → Vec n)) :=
  fun i => ⟨fun _ => X i,lowHeight_X hu i,fun _ _ => (eval_X _).symm⟩

theorem PolynomialMap.append {k : ℕ} {g : ℕ → Vec n → Vec k} (hf : PolynomialMap L u f) (hg : PolynomialMap L u g) :
    PolynomialMap L u (fun a w => Fin.append (f a w) (g a w)) := by
  intro i
  induction i using Fin.addCases with
  | left i => simpa only [Fin.append_left] using hf i
  | right i => simpa only [Fin.append_right] using hg i

theorem PolynomialMap.conjugate (hf : PolynomialMap L u f) :
    PolynomialMap L u (fun a w => star (f a (star w))) := by
  intro i
  obtain ⟨p,hp,he⟩ := hf i
  refine ⟨_,MaximalSystem.low_conj hp,fun a w => ?_⟩
  change star (f a (star w) i) = _
  rw [he,← MaximalSystem.eval_conj,star_star]

theorem PolynomialMap.zero (hf : PolynomialMap L u f) (hu : Tendsto u (L : Filter ℕ) atTop)
    (N : MaximalSystem L u x) (hp : LowHeight L u p) :
    ∀ᶠ a in (L : Filter ℕ), eval (f a (x a)) (p a) = 0 → ∀ᶠ w in 𝓝 (x a),
      w ∈ PrimeChart.locus (N.prime a) → eval (f a w) (p a) = 0 := by
  by_cases he : ∀ᶠ a in (L : Filter ℕ), eval (f a (x a)) (p a) = 0
  swap
  · exact (Ultrafilter.eventually_not.mpr he).mono fun _ h h' => (h h').elim
  obtain ⟨M⟩ := exists_maximalSystem hu (fun a => f a (x a))
  filter_upwards [(M.low_iff hu hp).mpr he,hf.maps hu N M] with a he hh _
  exact hh.mono fun _ h hw => h hw _ he

theorem PolynomialMap.re_zero (hf : PolynomialMap L u f) (hu : Tendsto u (L : Filter ℕ) atTop)
    (N : MaximalSystem L u x) (hp : LowHeight L u p) :
    ∀ᶠ a in (L : Filter ℕ), star (x a) = x a → (eval (f a (x a)) (p a)).re = 0 → ∀ᶠ w in 𝓝 (x a),
      w ∈ PrimeChart.locus (N.prime a) → star w = w → (eval (f a w) (p a)).re = 0 := by
  let j : Fin m ↪ Fin (m+m) := Fin.castAddEmb m
  let k : Fin m ↪ Fin (m+m) := Fin.natAddEmb m
  let g := fun a w => Fin.append (f a w) (star (f a (star w)))
  let q := fun a => rename j (p a) + rename k ((p a).map (starRingEnd ℂ))
  have hg : PolynomialMap L u g := hf.append hf.conjugate
  have hq : LowHeight L u q := (hp.rename j).add ((MaximalSystem.low_conj hp).rename k) hu
  have hh (a) (w : Vec n) (hr : star w = w) : eval (g a w) (q a) = 0 ↔ (eval (f a w) (p a)).re = 0 := by
    have hj : g a w ∘ j = f a w := funext fun _ => Fin.append_left ..
    have hk : g a w ∘ k = star (f a w) := by
      unfold g
      rw [hr]
      exact funext fun _ => Fin.append_right ..
    unfold q
    rw [map_add,eval_rename,eval_rename,hj,hk,MaximalSystem.eval_conj]
    constructor
    · intro h
      have he := congrArg Complex.re h
      change (eval (f a w) (p a)).re + (eval (f a w) (p a)).re = 0 at he
      linarith
    intro h
    apply Complex.ext <;> simp [h]
  filter_upwards [hg.zero hu N hq] with a h hx he
  filter_upwards [h ((hh a _ hx).mpr he)] with w h hw hr
  exact (hh a w hr).mp (h hw)

theorem PolynomialMap.nonneg (hf : PolynomialMap L u f) (hu : Tendsto u (L : Filter ℕ) atTop)
    (N : MaximalSystem L u x) (hp : LowHeight L u p) :
    ∀ᶠ a in (L : Filter ℕ), star (x a) = x a → 0 ≤ (eval (f a (x a)) (p a)).re → ∀ᶠ w in 𝓝 (x a),
      w ∈ PrimeChart.locus (N.prime a) → star w = w → 0 ≤ (eval (f a w) (p a)).re := by
  filter_upwards [hf.re_zero hu N hp] with a h hx he
  rcases he.eq_or_lt with he | he
  · exact (h hx he.symm).mono fun _ h hw hr => (h hw hr).ge
  have hc := Complex.continuous_re.comp ((p a).continuous_eval.comp (hf.continuous a))
  exact (hc.continuousAt.eventually (eventually_ge_nhds he)).mono fun _ h _ _ => h

end
end ZilberPink.Precision.RealSampling
