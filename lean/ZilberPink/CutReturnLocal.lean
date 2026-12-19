import ZilberPink.ReachableMotion
import ZilberPink.LevelReturnPoints

/-!
# Varying just one free value in a regular polynomial chart
-/

namespace ZilberPink.Precision.Locus

open Set Function Filter Metric Coordinates MvPolynomial PrimeChart Separation Module RealSampling
open scoped Topology
noncomputable section

variable {n : ℕ}

variable {s : Finset (Fin n)} {p : PolyField n} {y : Vec n}

theorem exists_free_index (h : 0 < dimension s) : ∃ i, i ∉ s := by
  by_contra! hh
  have hs : free s = ⊥ := by
    apply le_bot_iff.mp
    exact fun v hv => funext fun i => hv i (hh i)
  rw [dimension,hs,finrank_bot] at h
  exact lt_irrefl _ h

theorem Chart.move_free (A : Chart s p y) {V : Set (Vec n)} (ho : IsOpen V)
    (hy : y ∈ regularRegion s p V) {i : Fin n} (hi : i ∉ s) {D : Set ℂ} (hD : Dense D) :
    ∃ w, JoinedIn (regularRegion s p V ∩ PrimeChart.locus A.prime) y w ∧
      eval w (p i) ∈ D ∧ ∀ j ≠ i, eval w (p j) = eval y (p j) := by
  have h : Pi.single i (1:ℂ) ∈ free s := by
    intro j hj
    have h : j ≠ i := fun e => hi (e ▸ hj)
    simp [h]
  obtain ⟨v,hv⟩ := (range_directions s _).mpr h
  let b := eval y (p i)
  let u := fun z : ℂ => (z-b) • v
  have hu : Tendsto u (𝓝 b) (𝓝 0) := by
    have ht : Continuous u := (continuous_id.sub continuous_const).smul continuous_const
    simpa only [u,sub_self,zero_smul] using ht.tendsto b
  have hc : Tendsto (A.c ∘ u) (𝓝 b) (𝓝 y) := by
    simpa only [A.center] using A.analytic.continuousAt.tendsto.comp hu
  have hd : ∀ᶠ t in 𝓝 y, (atPoint p t).det ≠ 0 := by
    have h : eval y (jac p).det ≠ 0 := by rw [RingHom.map_det]; exact A.det
    exact ((jac p).det.continuous_eval.continuousAt.eventually_ne h).mono fun t ht => by
      rw [RingHom.map_det] at ht
      exact ht
  have hr := hc.eventually ((ho.eventually_mem hy.1).and (hd.and (A.near_region ho hy)))
  obtain ⟨z,hz,he,ho',hd',hj⟩ := ((mem_closure_iff_frequently.mp (hD b)).and_eventually
    ((hu.eventually A.equation).and hr)).exists
  let w := A.c (u z)
  have hh (j) : eval w (p j) = eval y (p j) + (z-b) * (Pi.single i (1:ℂ) : Vec n) j := by
    change values p w = values p y + directions s ((z-b) • v) at he
    rw [map_smul,hv] at he
    exact congrFun he j
  have hv (j) (h : j ≠ i) : eval w (p j) = eval y (p j) := by simp [hh,h]
  have hw : w ∈ regularRegion s p V := ⟨ho',hd',fun j h => (hv j (fun e => hi (e ▸ h))).trans (hy.2.2 j h)⟩
  refine ⟨w,A.joined_prime ho (hj hw).1,?_,hv⟩
  have he : eval w (p i) = z := by rw [hh,Pi.single_eq_same,mul_one]; dsimp [b]; ring
  rwa [he]

end
end ZilberPink.Precision.Locus
