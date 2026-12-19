import ZilberPink.RealSamplingConstants

/-!
# Low polynomial maps preserve exact low prime germs
-/

namespace ZilberPink.Precision.RealSampling

open Filter Coordinates MvPolynomial PrimeChart Separation Locus
open scoped Topology
noncomputable section

variable {n : ℕ} {L : Ultrafilter ℕ} {u : ℕ → ℕ} {x : ℕ → Vec n} {S : ℕ → Set (Vec n)}
variable {m : ℕ} {f : ℕ → Vec n → Vec m}

def PolynomialMap (L : Ultrafilter ℕ) (u : ℕ → ℕ) (f : ℕ → Vec n → Vec m) : Prop :=
  ∀ i, ∃ q : ℕ → JetRing n, LowHeight L u q ∧ ∀ a w, f a w i = eval w (q a)

private theorem onto_of_eq {z : ℕ → Vec m} (H : MaximalSystem L u z) (N : MaximalSystem L u x)
    (j : Fin n ↪ Fin m) (hu : Tendsto u (L : Filter ℕ) atTop) (he : x = fun a => z a ∘ j) :
    ∀ᶠ a in (L : Filter ℕ), LocallyOnto j (z a) (H.prime a) (N.prime a) := by
  subst x
  exact H.exact_onto j N hu

private theorem PolynomialMap.graph {d : ℕ} (h : PolynomialMap L u f) (hu : Tendsto u (L : Filter ℕ) atTop)
    {z : ℕ → Vec d} (H : MaximalSystem L u z) {j : Fin n ↪ Fin d} {k : Fin m ↪ Fin d}
    (hj : ∀ a, z a ∘ j = x a) (hk : ∀ a, z a ∘ k = f a (x a)) (i : Fin m) :
    ∀ᶠ a in (L : Filter ℕ), ∀ y ∈ PrimeChart.locus (H.prime a), y (k i) = f a (y ∘ j) i := by
  obtain ⟨q,hq,h⟩ := h i
  have hl := (lowHeight_X hu (k i)).sub (hq.rename j) hu
  have hh := (H.low_iff hu hl).mpr (.of_forall fun a => by
    simp only [map_sub,eval_X,eval_rename,hj,← h,sub_eq_zero]
    exact congrFun (hk a) i)
  filter_upwards [hh] with a hh y hy
  simpa only [map_sub,eval_X,eval_rename,← h,sub_eq_zero] using hy _ hh

theorem PolynomialMap.maps (h : PolynomialMap L u f) (hu : Tendsto u (L : Filter ℕ) atTop)
    (N : MaximalSystem L u x) (M : MaximalSystem L u (fun a => f a (x a))) :
    ∀ᶠ a in (L : Filter ℕ), ∀ᶠ w in 𝓝 (x a),
      w ∈ PrimeChart.locus (N.prime a) → f a w ∈ PrimeChart.locus (M.prime a) := by
  let j : Fin n ↪ Fin (n+m) := Fin.castAddEmb m
  let k : Fin m ↪ Fin (n+m) := Fin.natAddEmb n
  let z := fun a => Fin.append (x a) (f a (x a))
  have hj (a) : z a ∘ j = x a := funext fun i => Fin.append_left ..
  have hk (a) : z a ∘ k = f a (x a) := funext fun i => Fin.append_right ..
  obtain ⟨H⟩ := exists_maximalSystem hu z
  have he := h.graph hu H hj hk
  filter_upwards [eventually_all.mpr he,onto_of_eq H N j hu (funext fun a => (hj a).symm),
    M.exact_projection_mem H k hu (.of_forall fun a => (hk a).symm)] with a he hj' hk'
  have hl := hj' Set.univ univ_mem
  rw [hj a] at hl
  filter_upwards [hl] with w hl hw
  obtain ⟨y,_,hy,heq⟩ := hl hw
  have hh : y ∘ k = f a w := by rw [← heq]; exact funext fun i => he i y hy
  intro p hp
  simpa only [eval_rename,hh] using hy _ (hk' p hp)

theorem PolynomialMap.continuous (h : PolynomialMap L u f) (a : ℕ) : Continuous (f a) := by
  apply continuous_pi
  intro i
  obtain ⟨q,hq,hh⟩ := h i
  simp only [hh]
  exact (q a).continuous_eval

theorem PolynomialMap.small (h : PolynomialMap L u f) (hu : Tendsto u (L : Filter ℕ) atTop)
    (hx : Small L u x) : Small L u (fun a => f a (x a)) := by
  let j : Fin n ↪ Fin (n+m) := Fin.castAddEmb m
  let k : Fin m ↪ Fin (n+m) := Fin.natAddEmb n
  let z := fun a => Fin.append (x a) (f a (x a))
  have hj (a) : z a ∘ j = x a := funext fun i => Fin.append_left ..
  have hk (a) : z a ∘ k = f a (x a) := funext fun i => Fin.append_right ..
  obtain ⟨H⟩ := exists_maximalSystem hu z
  have he := h.graph hu H hj hk
  have hh (i) := (H.low_iff hu ((lowHeight_X hu (j i)).sub (hx.coeff i) hu)).mpr (.of_forall fun a => by
    simp only [map_sub,eval_X,eval_C,sub_eq_zero]
    exact congrFun (hj a) i)
  have hs : Small L u z := by
    apply small_of_singleton H hu
    filter_upwards [eventually_all.mpr he,eventually_all.mpr hh] with a he hh y hy
    have hy' : y ∘ j = x a := funext fun i => by
      simpa only [map_sub,eval_X,eval_C,sub_eq_zero,Function.comp_apply] using hy _ (hh i)
    apply _root_.funext
    refine Fin.addCases (fun i => congrFun (hy'.trans (hj a).symm) i) (fun i => ?_)
    exact (he i y hy).trans (by rw [hy']; exact (congrFun (hk a) i).symm)
  simpa only [hk] using hs.select hu k

end
end ZilberPink.Precision.RealSampling
