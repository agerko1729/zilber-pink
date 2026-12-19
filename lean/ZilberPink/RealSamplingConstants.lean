import ZilberPink.RealSamplingCost
import ZilberPink.AAZRing

/-!
# Coordinate tests and subpower cost of a tuple
-/

namespace ZilberPink.Precision.RealSampling

open Filter Coordinates MvPolynomial PrimeChart Separation Locus
open scoped Topology
noncomputable section

variable {n : ℕ} {L : Ultrafilter ℕ} {u : ℕ → ℕ} {x : ℕ → Vec n} {S : ℕ → Set (Vec n)}

theorem Small.coeff {I : Type} (h : Small L u x) (i : Fin n) :
    LowHeight L u (fun a => (C (x a i) : MvPolynomial I ℂ)) := by
  classical
  obtain ⟨b,hb,he⟩ := h
  refine ⟨b,b,b,hb,hb,hb,?_⟩
  filter_upwards [he] with a ha
  obtain ⟨J,hJ,_,ht,hd,hh⟩ := ha
  letI := hJ
  let y : Fin n → J := fun k => ⟨x a k,ht k⟩
  refine ⟨J,inferInstance,hJ,algebraMap J ℂ,C (y i),hd,by simp,fun e => ?_,by rw [map_C]; rfl⟩
  by_cases he : e = 0
  · rw [he,coeff_C,if_pos rfl]
    exact hh J le_rfl y rfl i
  rw [coeff_C,if_neg (Ne.symm he)]
  exact HeightLE.zero (b a)

theorem singleton_of_constants (N : MaximalSystem L u x) (hu : Tendsto u (L : Filter ℕ) atTop)
    (hx : ∀ i, LowHeight L u (fun a => (C (x a i) : JetRing n))) :
    ∀ᶠ a in (L : Filter ℕ), ∀ w ∈ PrimeChart.locus (N.prime a), w = x a := by
  have h (i) := (N.low_iff hu ((lowHeight_X hu i).sub (hx i) hu)).mpr (.of_forall fun _ => by simp)
  filter_upwards [eventually_all.mpr h] with a h w hw
  exact funext fun i => by simpa only [map_sub,eval_X,eval_C,sub_eq_zero] using hw _ (h i)

theorem small_of_constants (hu : Tendsto u (L : Filter ℕ) atTop)
    (hx : ∀ i, LowHeight L u (fun a => (C (x a i) : JetRing n))) : Small L u x := by
  obtain ⟨N⟩ := exists_maximalSystem hu x
  exact small_of_singleton N hu (singleton_of_constants N hu hx)

theorem Small.separated (h : Small L u x) (hu : Tendsto u (L : Filter ℕ) atTop)
    (N : MaximalSystem L u x) : N.SeparatedAt 0 x :=
  MaximalSystem.SeparatedAt.of_singleton N hu (singleton_of_constants N hu h.coeff)

theorem Small.select {d} (h : Small L u x) (hu : Tendsto u (L : Filter ℕ) atTop) (j : Fin d → Fin n) :
    Small L u (fun a => x a ∘ j) :=
  small_of_constants hu fun i => h.coeff (j i)

end
end ZilberPink.Precision.RealSampling
