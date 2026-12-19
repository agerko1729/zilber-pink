import Mathlib.Analysis.Matrix.Normed
import ZilberPink.GenericProjection
import ZilberPink.MTConnected
import ZilberPink.MTQuotient

/-!
# A holomorphic section over the closure of a matrix image

The graph of the linear projection over a group with prime
vanishing ideal also has prime vanishing ideal. A generic
holomorphic section of the affine graph stays in the actual
graph when the source determinant is nonzero.
-/

namespace ZilberPink.Coordinates.MTQuotient

open Set Filter MatrixWords
open scoped Topology Matrix.Norms.Elementwise

variable {r s : ℕ} (P : MTQuotient r s) {G : Set (Mat r)}

private abbrev Index (r s : ℕ) := (Fin r × Fin r) ⊕ (Fin s × Fin s)

private def flat (A : Mat r) (ij : Fin r × Fin r) : ℂ := A ij.1 ij.2

private def readLeft (v : Index r s → ℂ) : Mat r := fun i j => v (.inl (i, j))

private noncomputable def graph (A : Mat r) : Index r s → ℂ :=
  Sum.elim (flat A) (flat (P.l A))

private noncomputable def graphPoly : Index r s → Pol r
  | .inl i => MvPolynomial.X i
  | .inr j => ∑ t, (∑ u, MvPolynomial.C (P.q j.1 u) * MvPolynomial.X (u, t)) *
      MvPolynomial.C (P.sectionMap t j.2)

private theorem eval_graphPoly (A : Mat r) (i : Index r s) : eval A (P.graphPoly i) = P.graph A i := by
  cases i <;> simp [graphPoly, graph, flat, eval, l_apply, Matrix.mul_apply]

private theorem prime_graph (hp : (vanishing G).IsPrime) :
    (MvPolynomial.vanishingIdeal ℂ (P.graph '' G)).IsPrime := by
  let q := MvPolynomial.aeval (R := ℂ) P.graphPoly
  have hq (A : Mat r) (p : MvPolynomial (Index r s) ℂ) :
      eval A (q p) = MvPolynomial.aeval (P.graph A) p := by
    let φ := MvPolynomial.aeval (R := ℂ) (flat A)
    have hz : (fun i => φ (P.graphPoly i)) = P.graph A := funext (P.eval_graphPoly A)
    have he := MvPolynomial.comp_aeval_apply P.graphPoly φ p
    rw [hz] at he
    exact he
  have he : MvPolynomial.vanishingIdeal ℂ (P.graph '' G) = (vanishing G).comap q.toRingHom := by
    ext p
    change (∀ u ∈ P.graph '' G, MvPolynomial.aeval u p = 0) ↔ q p ∈ vanishing G
    simp only [forall_mem_image, mem_vanishing, hq]
  rw [he]
  exact (PrimeSpectrum.comap q.toRingHom ⟨vanishing G, hp⟩).isPrime

private theorem mem_graph (hG : RationalGroup G) {v : Index r s → ℂ}
    (hv : v ∈ MvPolynomial.zeroLocus ℂ (MvPolynomial.vanishingIdeal ℂ (P.graph '' G)))
    (hd : (readLeft v).det ≠ 0) : readLeft v ∈ G ∧ flat (P.l (readLeft v)) = v ∘ Sum.inr := by
  have hc (p : MvPolynomial (Index r s) ℂ)
      (h : ∀ A ∈ G, MvPolynomial.eval (P.graph A) p = 0) : MvPolynomial.eval v p = 0 :=
    hv p (fun _ ⟨A, hA, he⟩ => he ▸ h A hA)
  have he (y : Index r s → ℂ) (p : Pol r) :
      MvPolynomial.eval y (MvPolynomial.rename Sum.inl p) = eval (readLeft y) p := by
    rw [MvPolynomial.eval_rename]
    rfl
  constructor
  · apply hG.mem_of_affine _ hd
    intro p h
    rw [← he]
    apply hc
    intro A hA
    rw [he]
    exact h A hA
  funext i
  let j : Index r s := .inr i
  let p := MvPolynomial.rename Sum.inl (P.graphPoly j) - MvPolynomial.X j
  have hq (y : Index r s → ℂ) : MvPolynomial.eval y p = P.graph (readLeft y) j - y j := by
    simp only [p, map_sub, he, eval_graphPoly, MvPolynomial.eval_X]
  have h := hc p (fun A _ => by rw [hq, show readLeft (P.graph A) = A from rfl, sub_self])
  rw [hq, sub_eq_zero] at h
  exact h

/-- Over some point of the image an ambient holomorphic map
lifts the germ of its entire affine closure. -/
theorem exists_generic_lift (hG : RationalGroup G) (hp : (vanishing G).IsPrime) :
    ∃ A ∈ G, ∃ L : Mat s → Mat r, AnalyticAt ℂ L (P.l A) ∧ L (P.l A) = A ∧
      ∀ᶠ B in 𝓝 (P.l A), B ∈ affine (P.l '' G) → L B ∈ G ∧ P.l (L B) = B := by
  obtain ⟨p, hn, h⟩ := Elimination.generic_section (P.prime_graph hp) Sum.inr Sum.inr_injective
  obtain ⟨u, ⟨A, hA, rfl⟩, hu⟩ : ∃ u ∈ P.graph '' G, MvPolynomial.eval u p ≠ 0 := by
    by_contra! he
    exact hn he
  obtain ⟨f, hf, hf₀, he⟩ := h _ ⟨A, hA, rfl⟩ hu
  have ha' : AnalyticAt ℂ (fun (U : Mat s) i j => U i j) (P.l A) := analyticAt_id
  have ha : AnalyticAt ℂ flat (P.l A) := analyticAt_pi_iff.mpr fun ij =>
    analyticAt_pi_iff.mp (analyticAt_pi_iff.mp ha' ij.1) ij.2
  let L := readLeft ∘ f ∘ flat
  have hL : AnalyticAt ℂ L (P.l A) := analyticAt_pi_iff.mpr fun i => analyticAt_pi_iff.mpr fun j =>
    analyticAt_pi_iff.mp (hf.comp_of_eq ha rfl) (.inl (i, j))
  have hL₀ : L (P.l A) = A := congrArg readLeft hf₀
  have hdet : (L (P.l A)).det ≠ 0 := by rw [hL₀]; exact hG.det_ne hA
  refine ⟨A, hA, L, hL, hL₀, ?_⟩
  filter_upwards [ha.continuousAt.tendsto.eventually he,
    (continuous_id.matrix_det.continuousAt.comp hL.continuousAt).eventually_ne hdet] with B hB hd hm
  have ht : flat B ∈ MvPolynomial.zeroLocus ℂ (MvPolynomial.vanishingIdeal ℂ
      ((fun u => u ∘ Sum.inr) '' (P.graph '' G))) := by
    intro q hq
    apply hm q
    rintro _ ⟨T, hT, rfl⟩
    exact hq _ ⟨P.graph T, ⟨T, hT, rfl⟩, rfl⟩
  obtain ⟨hv, heq⟩ := hB ht
  obtain ⟨hg, hr⟩ := P.mem_graph hG hv hd
  exact ⟨hg, funext fun i => funext fun j => congrFun (hr.trans heq) (i, j)⟩

end ZilberPink.Coordinates.MTQuotient
