import ZilberPink.RationalLieSpace

/-!
# Real tangent directions of a rational group

The exponential realizes every real direction of the holomorphic
Lie space by a real-analytic one-parameter subgroup. Conversely,
complexification of the entries of a real-analytic arc gives a
holomorphic tangent, and conjugation fixes its derivative.
-/

namespace ZilberPink.Coordinates

open Filter
open scoped Topology

variable {r : ℕ} {G : Set (Mat r)} {A : Mat r}

/-- The full exponential flow of a Lie direction lies in the group. -/
theorem RationalGroup.expFlow_mem (hG : RationalGroup G) (hA : A ∈ lieSpace hG) (t : ℝ) :
    expFlow A t ∈ G := by
  apply hG.mem_of_flow (expFlow_zero A) (expFlow_add A)
    (fun i j => (expFlow_deriv A i j).differentiableAt) _ t
  have he : (fun i j => deriv (fun u => expFlow A u i j) 0) = A :=
    Matrix.ext fun i j => (expFlow_deriv A i j).deriv
  rw [he]
  exact hA

theorem RationalGroup.exp_mem (hG : RationalGroup G) (hA : A ∈ lieSpace hG) :
    NormedSpace.exp A ∈ G := by
  simpa only [expFlow, one_smul] using hG.expFlow_mem hA 1

/-- The same containment holds at arbitrary complex times. -/
theorem RationalGroup.exp_smul_mem (hG : RationalGroup G) (hA : A ∈ lieSpace hG) (z : ℂ) :
    NormedSpace.exp (z • A) ∈ G :=
  hG.exp_mem ((lieSpace hG).smul_mem z hA)

theorem expFlow_real (hA : A.map (starRingEnd ℂ) = A) (t : ℝ) :
    (expFlow A t).map (starRingEnd ℂ) = expFlow A t := by
  have ht : (t • A).conjTranspose.transpose = t • A := by
    ext i j
    have he : starRingEnd ℂ (A i j) = A i j := congrFun (congrFun hA i) j
    change starRingEnd ℂ (t • A i j) = t • A i j
    rw [Complex.real_smul, map_mul, Complex.conj_ofReal, he]
  change (NormedSpace.exp (t • A)).conjTranspose.transpose = NormedSpace.exp (t • A)
  rw [← Matrix.exp_conjTranspose, ← Matrix.exp_transpose, ht]

/-- Real elements of the Lie space are exactly the derivatives
of real-valued, real-analytic group arcs through the identity. -/
theorem RationalGroup.real_lie_iff_arc (hG : RationalGroup G) (A : Mat r) :
    A ∈ lieSpace hG ∧ A.map (starRingEnd ℂ) = A ↔
      ∃ f : ℝ → Mat r, f 0 = 1 ∧
        (∀ᶠ t in 𝓝 0, f t ∈ G ∧ (f t).map (starRingEnd ℂ) = f t) ∧
        ∀ i j, AnalyticAt ℝ (fun t => f t i j) 0 ∧ deriv (fun t => f t i j) 0 = A i j := by
  constructor
  · rintro ⟨hA, hr⟩
    exact ⟨expFlow A, expFlow_zero A,
      Eventually.of_forall fun t => ⟨hG.expFlow_mem hA t, expFlow_real hr t⟩,
      fun i j => ⟨expFlow_analytic A i j, (expFlow_deriv A i j).deriv⟩⟩
  · rintro ⟨f, h₀, hm, hf⟩
    have ha := hG.real_deriv_mem_lie h₀ (hm.mono fun _ h => h.1) (fun i j => (hf i j).1)
    have he : (fun i j => deriv (fun t => f t i j) 0) = A := Matrix.ext fun i j => (hf i j).2
    rw [he] at ha
    refine ⟨ha, ?_⟩
    ext i j
    have hd : HasDerivAt (fun t => f t i j) (A i j) 0 :=
      (hf i j).2 ▸ (hf i j).1.differentiableAt.hasDerivAt
    have hc : HasDerivAt (fun t => starRingEnd ℂ (f t i j)) (starRingEnd ℂ (A i j)) 0 :=
      Complex.conjCLE.hasFDerivAt.comp_hasDerivAt 0 hd
    have hr : (fun t => f t i j) =ᶠ[𝓝 0] (fun t => starRingEnd ℂ (f t i j)) :=
      hm.mono fun _ h => (congrFun (congrFun h.2 i) j).symm
    exact (hc.congr_of_eventuallyEq hr).unique hd

end ZilberPink.Coordinates
