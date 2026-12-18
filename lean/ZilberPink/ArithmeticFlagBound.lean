import ZilberPink.ClosureFlagBound
import ZilberPink.IntegralTensorEquations
import ZilberPink.RationalLieSpace

/-!
# Differential rank in an arithmetic closure of flags

On invertible frames both the filtered detector condition and
the orbit rank bound of a rational group admit integral polynomial
equations. The derivative bound at a polarized center therefore
holds on the locus of all integral relations of the reference
frames. This locus can be larger than their complex Zariski closure.
-/

namespace ZilberPink.Coordinates

open Filter Tensor
open scoped Topology

variable {r d m k : ℕ} {a : Fin r → ℤ} {w n : ℤ} {F : Vec d → Mat r}
    {H B : Mat r} {Q Q' : Matrix (Fin r) (Fin r) ℚ} {G S : Set (Mat r)}

/-- Common zero set inside GL of all integer polynomial relations.
This uses integral coefficients even when the reference flag itself
is transcendental. -/
def arithmeticFrameClosure (S : Set (Mat r)) : Set (Mat r) :=
  {B | B.det ≠ 0 ∧ ∀ p : MvPolynomial (Fin r × Fin r) ℤ,
    (∀ A ∈ S, MvPolynomial.eval₂ (Int.castRingHom ℂ) (fun ij => A ij.1 ij.2) p = 0) →
      MvPolynomial.eval₂ (Int.castRingHom ℂ) (fun ij => B ij.1 ij.2) p = 0}

theorem frameClosure_subset_arithmeticFrameClosure (S : Set (Mat r)) :
    frameClosure S ⊆ arithmeticFrameClosure S := by
  rintro B ⟨hd, hc⟩
  refine ⟨hd, fun p hp => ?_⟩
  rw [← MvPolynomial.eval_map]
  apply hc
  simpa only [MvPolynomial.eval_map] using hp

@[simp] theorem frameClosure_arithmeticFrameClosure (S : Set (Mat r)) :
    frameClosure (arithmeticFrameClosure S) = arithmeticFrameClosure S := by
  apply Set.Subset.antisymm
  · intro B h
    obtain ⟨hd, hc⟩ := frameClosure_subset_arithmeticFrameClosure _ h
    exact ⟨hd, fun p hp => hc p (fun _ ha => ha.2 p hp)⟩
  · exact fun B h => ⟨h.1, fun _ hp => hp B h⟩

/-- For a finite family one may first form the union and then take
the arithmetic closure. -/
theorem mem_arithmeticFrameClosure_iUnion_iff {J : Type} [Finite J] {r : ℕ}
    (S : J → Set (Mat r)) (B : Mat r) :
    B ∈ arithmeticFrameClosure (⋃ j, S j) ↔ ∃ j, B ∈ arithmeticFrameClosure (S j) := by
  classical
  constructor
  · intro h
    by_contra! hn
    letI := Fintype.ofFinite J
    have he (j : J) : ∃ p : MvPolynomial (Fin r × Fin r) ℤ,
        (∀ A ∈ S j, MvPolynomial.eval₂ (Int.castRingHom ℂ) (fun ij => A ij.1 ij.2) p = 0) ∧
          MvPolynomial.eval₂ (Int.castRingHom ℂ) (fun ij => B ij.1 ij.2) p ≠ 0 := by
      by_contra! hz
      exact hn j ⟨h.1, hz⟩
    choose p hz hne using he
    have hprod := h.2 (∏ j, p j) (by
      intro A hA
      obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hA
      rw [MvPolynomial.eval₂_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ j) (hz j A hj))
    rw [MvPolynomial.eval₂_prod] at hprod
    exact Finset.prod_ne_zero_iff.mpr (fun j _ => hne j) hprod
  · rintro ⟨j, hd, h⟩
    exact ⟨hd, fun p hp => h p (fun A hA => hp A (Set.mem_iUnion_of_mem j hA))⟩

/-- A finite list of integer equations suffices to test both
conditions on any invertible frame. -/
theorem Tensor.LineDetector.integral_flag_equations (D : LineDetector G) (hG : RationalGroup G)
    (w : ℤ) (a : Fin r → ℤ) (n : ℤ) :
    ∃ E : Finset (MvPolynomial (Fin r × Fin r) ℤ), ∀ B : Mat r, B.det ≠ 0 →
      ((∀ s, weight w a s < 0 → (rho D.m D.k B⁻¹).mulVec D.v s = 0) ∧
        Filtered.rank (parabolicSpace a B) (lieSpace hG) ≤ n ↔
        ∀ p ∈ E, MvPolynomial.eval₂ (Int.castRingHom ℂ) (fun ij => B ij.1 ij.2) p = 0) := by
  classical
  obtain ⟨E, hE⟩ := integral_weight_equations D.integral w a 0
  obtain ⟨R, hR⟩ := hG.integral_rank_equations a n
  refine ⟨E ∪ R, fun B hB => ?_⟩
  rw [hE B hB, hR B hB, Finset.forall_mem_union]

theorem Tensor.vanishing_below_on_arithmeticFrameClosure {v : Word r m k → ℂ}
    (hi : IntegralVec v) (hS : ∀ A ∈ S, A.det ≠ 0)
    (hv : ∀ A ∈ S, ∀ s, weight w a s < n → (rho m k A⁻¹).mulVec v s = 0)
    (hB : B ∈ arithmeticFrameClosure S) :
    ∀ s, weight w a s < n → (rho m k B⁻¹).mulVec v s = 0 := by
  obtain ⟨E, hE⟩ := integral_weight_equations hi w a n
  exact (hE B hB.1).mpr fun p hp => hB.2 p (fun C hC => (hE C (hS C hC)).mp (hv C hC) p hp)

theorem RationalGroup.rank_le_on_arithmeticFrameClosure (hG : RationalGroup G)
    (hS : ∀ A ∈ S, A.det ≠ 0)
    (hr : ∀ A ∈ S, Filtered.rank (parabolicSpace a A) (lieSpace hG) ≤ n)
    (hB : B ∈ arithmeticFrameClosure S) :
    Filtered.rank (parabolicSpace a B) (lieSpace hG) ≤ n := by
  obtain ⟨E, hE⟩ := hG.integral_rank_equations a n
  exact (hE B hB.1).mpr fun p hp => hB.2 p (fun C hC => (hE C (hS C hC)).mp (hr C hC) p hp)

/-- One tensor and rank bound on a reference set suffice, even
if the set consists of frames from several different orbits. -/
theorem Tensor.LineDetector.rank_le_on_arithmeticClosure (D : LineDetector G) (hG : RationalGroup G)
    (hS : ∀ A ∈ S, A.det ≠ 0)
    (hv : ∀ A ∈ S, ∀ s, weight w a s < 0 → (rho D.m D.k A⁻¹).mulVec D.v s = 0)
    (hr : ∀ A ∈ S, Filtered.rank (parabolicSpace a A) (lieSpace hG) ≤ n)
    (hH : Polarized w a Q H) (hF : ∀ i j, AnalyticAt ℂ (fun t => F t i j) 0)
    (he : ∀ p, step a (F 0) p = step a H p) (hc : ∀ᶠ t in 𝓝 0, F t ∈ arithmeticFrameClosure S) :
    Filtered.rank (parabolicSpace a H) (frameDerivative F).range ≤ n := by
  rw [← frameClosure_arithmeticFrameClosure S] at hc
  exact D.rank_le_on_closure (S := arithmeticFrameClosure S) hG (fun _ h => h.1)
    (fun _ h => vanishing_below_on_arithmeticFrameClosure D.integral hS hv h)
    (fun _ h => hG.rank_le_on_arithmeticFrameClosure hS hr h) hH hF he hc

theorem rank_frameDerivative_le_of_arithmeticOrbitClosure (hG : RationalGroup G)
    (hB : Polarized w a Q' B) (hT : hodgeTorus w a B ⊆ G)
    (hH : Polarized w a Q H) (hF : ∀ i j, AnalyticAt ℂ (fun t => F t i j) 0)
    (he : ∀ p, step a (F 0) p = step a H p)
    (hc : ∀ᶠ t in 𝓝 0, F t ∈ arithmeticFrameClosure (orbitFrames a G B)) :
    Filtered.rank (parabolicSpace a H) (frameDerivative F).range ≤
      Filtered.rank (parabolicSpace a B) (lieSpace hG) := by
  obtain ⟨D⟩ := exists_lineDetector hG
  exact D.rank_le_on_arithmeticClosure hG (fun _ h => h.1)
    (fun _ h => D.filtered_on_orbitFrames hG hB hT h)
    (fun _ h => (hG.rank_eq_on_orbitFrames hB.basis h).le) hH hF he hc

variable {I : Type} [Countable I]

theorem exists_eventually_mem_arithmeticFrameClosure {S : I → Set (Mat r)}
    (hF : ∀ i j, AnalyticAt ℂ (fun t => F t i j) 0)
    (h : ∀ᶠ t in 𝓝 0, ∃ i, F t ∈ arithmeticFrameClosure (S i)) :
    ∃ i, ∀ᶠ t in 𝓝 0, F t ∈ arithmeticFrameClosure (S i) := by
  have hc : ∀ᶠ t in 𝓝 0, ∃ i, F t ∈ frameClosure (arithmeticFrameClosure (S i)) := by
    simpa only [frameClosure_arithmeticFrameClosure] using h
  simpa only [frameClosure_arithmeticFrameClosure] using exists_eventually_mem_frameClosure hF hc

theorem exists_arithmeticOrbitClosure_rank_bound {G : I → Set (Mat r)} {B : I → Mat r}
    {Q' : I → Matrix (Fin r) (Fin r) ℚ} (hG : ∀ i, RationalGroup (G i))
    (hB : ∀ i, Polarized w a (Q' i) (B i)) (hT : ∀ i, hodgeTorus w a (B i) ⊆ G i)
    (hH : Polarized w a Q H) (hF : ∀ i j, AnalyticAt ℂ (fun t => F t i j) 0)
    (he : ∀ p, step a (F 0) p = step a H p)
    (hc : ∀ᶠ t in 𝓝 0, ∃ i, F t ∈ arithmeticFrameClosure (orbitFrames a (G i) (B i))) :
    ∃ i, Filtered.rank (parabolicSpace a H) (frameDerivative F).range ≤
      Filtered.rank (parabolicSpace a (B i)) (lieSpace (hG i)) := by
  obtain ⟨i, hi⟩ := exists_eventually_mem_arithmeticFrameClosure hF hc
  exact ⟨i, rank_frameDerivative_le_of_arithmeticOrbitClosure (hG i) (hB i) (hT i) hH hF he hi⟩

namespace Variation

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X]
    {s N : ℕ} {M : ProjectiveModel X N} (V : Variation M r) {Z : Subvariety X}
    {i x : X} {S : Vec s → Mat r} {p : Vec d → Vec s} {Ψ : Vec d → Mat r}

/-- The flag inequality for a moving frame germ in countably many
arithmetic closures of marked source orbits. -/
theorem flag_bound_of_arithmeticOrbitClosures (j y : I → X)
    (hy : ∀ l, y l ∈ V.patch (j l)) (hz : ∀ l, y l ∈ (Z : Set X)) (hx : x ∈ V.patch i)
    (hS : ∀ l k, AnalyticAt ℂ (fun t => S t l k) 0)
    (he : ∀ q, step V.label (S 0) q = step V.label (V.H i x) q)
    (hp : AnalyticAt ℂ p 0) (hp₀ : p 0 = 0)
    (hΨ : ∀ l k, AnalyticAt ℂ (fun t => Ψ t l k) 0) (hΨ₀ : Ψ 0 = 1)
    (hc : ∀ᶠ t in 𝓝 0, ∃ l, (Ψ t)⁻¹ * S (p t) ∈
      arithmeticFrameClosure (orbitFrames V.label (V.markedGroup (j l) (y l)) (V.H (j l) (y l)))) :
    Filtered.rank (parabolicSpace V.label (V.H i x))
      (frameDerivative (fun t => (Ψ t)⁻¹ * S (p t))).range ≤ V.data.a Z := by
  let F := fun t => (Ψ t)⁻¹ * S (p t)
  have hF : ∀ l k, AnalyticAt ℂ (fun t => F t l k) 0 :=
    analytic_mul_frame (analytic_inverse_frame hΨ (by simp [hΨ₀]))
      (fun l k => (hS l k).comp_of_eq hp hp₀)
  have he' : ∀ q, step V.label (F 0) q = step V.label (V.H i x) q := by
    simpa only [F, hp₀, hΨ₀, inv_one, one_mul] using he
  obtain ⟨l, h⟩ := exists_arithmeticOrbitClosure_rank_bound (fun l => V.markedGroup_rational (hy l))
    (fun l => V.polarized (j l) (y l) (hy l)) (fun _ => torus_le_pointGroup _ _ _)
    (V.polarized i x hx) hF he' hc
  have hy' := (V.domain_isGreatest Z).2 ⟨y l, hz l, rfl⟩
  rw [V.chart_orbitRank (hy l)] at hy'
  exact h.trans hy'

end Variation
end ZilberPink.Coordinates
