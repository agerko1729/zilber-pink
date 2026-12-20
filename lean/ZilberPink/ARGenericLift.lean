import Mathlib.Topology.LocallyConstant.Basic
import ZilberPink.ARRegularHom
import ZilberPink.GenericProjection

/-!
# Local sections for regular homomorphisms

Clearing the entry denominators realizes the graph on the
invertible source as part of its affine closure. A holomorphic
section over a generic image point translates to a section at
the identity.
-/

namespace ZilberPink.Coordinates.RegularHom

open Set Filter MatrixWords
open scoped Topology Matrix.Norms.Elementwise

variable {r s : ℕ} {G : Set (Mat r)} {H : Set (Mat s)} {F : Mat r → Mat s}

private abbrev Index (r s : ℕ) := (Fin r × Fin r) ⊕ (Fin s × Fin s)

private def flat (A : Mat r) (ij : Fin r × Fin r) : ℂ := A ij.1 ij.2

private def readLeft (v : Index r s → ℂ) : Mat r := fun i j => v (.inl (i, j))

private def graph (F : Mat r → Mat s) (A : Mat r) : Index r s → ℂ :=
  Sum.elim (flat A) (flat (F A))

private theorem prime_graph (h : RegularHom G F) (hG : RationalGroup G) {S : Set (Mat r)}
    (hS : S ⊆ G) (hp : (vanishing S).IsPrime) :
    (MvPolynomial.vanishingIdeal ℂ (graph F '' S)).IsPrime := by
  have hr (i : Index r s) : FrameRegular (fun A => graph F A i) := by
    cases i with
    | inl i => exact FrameRegular.entry i.1 i.2
    | inr j => exact h.regular j.1 j.2
  have hz (p : MvPolynomial (Index r s) ℂ) : ∃ P : Pol r, ∀ A ∈ S,
      MvPolynomial.eval (graph F A) p = 0 ↔ eval A P = 0 := by
    obtain ⟨P, Q, he⟩ := FrameRegular.eval_polynomial hr p
    refine ⟨P, fun A hA => ?_⟩
    obtain ⟨hd, he⟩ := he A (hG.det_ne (hS hA))
    change MvPolynomial.eval (graph F A) p = eval A P / eval A Q at he
    change eval A Q ≠ 0 at hd
    rw [he, div_eq_zero_iff, or_iff_left hd]
  constructor
  · intro he
    have h₁ : 1 ∈ MvPolynomial.vanishingIdeal ℂ (graph F '' S) := by rw [he]; trivial
    apply hp.ne_top
    apply (Ideal.eq_top_iff_one _).mpr
    exact (mem_vanishing 1).mpr fun A hA => (map_one _).trans
      ((map_one _).symm.trans (h₁ _ ⟨A, hA, rfl⟩))
  intro p q hpq
  obtain ⟨P, hP⟩ := hz p
  obtain ⟨Q, hQ⟩ := hz q
  have hh : P * Q ∈ vanishing S := by
    apply (mem_vanishing _).mpr
    intro A hA
    have hj : MvPolynomial.eval (graph F A) (p * q) = 0 := hpq _ ⟨A, hA, rfl⟩
    simpa only [map_mul, mul_eq_zero, hP A hA, hQ A hA] using hj
  rcases hp.mem_or_mem hh with hu | hu
  · left
    rintro _ ⟨A, hA, rfl⟩
    exact (hP A hA).mpr ((mem_vanishing _).mp hu A hA)
  right
  rintro _ ⟨A, hA, rfl⟩
  exact (hQ A hA).mpr ((mem_vanishing _).mp hu A hA)

private theorem mem_graph (h : RegularHom G F) (hG : RationalGroup G) {v : Index r s → ℂ}
    (hv : v ∈ MvPolynomial.zeroLocus ℂ (MvPolynomial.vanishingIdeal ℂ (graph F '' G)))
    (hd : (readLeft v).det ≠ 0) : readLeft v ∈ G ∧ flat (F (readLeft v)) = v ∘ Sum.inr := by
  have hc (p : MvPolynomial (Index r s) ℂ)
      (h : ∀ A ∈ G, MvPolynomial.eval (graph F A) p = 0) : MvPolynomial.eval v p = 0 :=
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
  obtain ⟨p, q, hh⟩ := h.regular i.1 i.2
  let t := MvPolynomial.X j * MvPolynomial.rename Sum.inl q - MvPolynomial.rename Sum.inl p
  have ht (y : Index r s → ℂ) :
      MvPolynomial.eval y t = y j * eval (readLeft y) q - eval (readLeft y) p := by
    simp only [t, map_sub, map_mul, he, MvPolynomial.eval_X]
  have hz : MvPolynomial.eval v t = 0 := by
    apply hc
    intro A hA
    rw [ht, sub_eq_zero]
    obtain ⟨hn, heq⟩ := hh A (hG.det_ne hA)
    exact (eq_div_iff hn).mp heq
  rw [ht, sub_eq_zero] at hz
  obtain ⟨hn, heq⟩ := hh (readLeft v) hd
  exact heq.trans ((eq_div_iff hn).mpr hz).symm

/-- Over some point of the image an ambient holomorphic map
lifts the germ of its entire affine closure. -/
theorem exists_generic_lift_mem (hF : RegularHom G F) (hG : RationalGroup G) {S : Set (Mat r)}
    (hS : S ⊆ G) (hp : (vanishing S).IsPrime) :
    ∃ A ∈ S, ∃ L : Mat s → Mat r, AnalyticAt ℂ L (F A) ∧ L (F A) = A ∧
      ∀ᶠ B in 𝓝 (F A), B ∈ affine (F '' S) → L B ∈ G ∧ F (L B) = B := by
  obtain ⟨p, hn, h⟩ := Elimination.generic_section (hF.prime_graph hG hS hp) Sum.inr Sum.inr_injective
  obtain ⟨u, ⟨A, hA, rfl⟩, hu⟩ : ∃ u ∈ graph F '' S, MvPolynomial.eval u p ≠ 0 := by
    by_contra! he
    exact hn he
  obtain ⟨f, hf, hf₀, he⟩ := h _ ⟨A, hA, rfl⟩ hu
  have ha' : AnalyticAt ℂ (fun (U : Mat s) i j => U i j) (F A) := analyticAt_id
  have ha : AnalyticAt ℂ flat (F A) := analyticAt_pi_iff.mpr fun ij =>
    analyticAt_pi_iff.mp (analyticAt_pi_iff.mp ha' ij.1) ij.2
  let L := readLeft ∘ f ∘ flat
  have hL : AnalyticAt ℂ L (F A) := analyticAt_pi_iff.mpr fun i => analyticAt_pi_iff.mpr fun j =>
    analyticAt_pi_iff.mp (hf.comp_of_eq ha rfl) (.inl (i, j))
  have hL₀ : L (F A) = A := congrArg readLeft hf₀
  have hdet : (L (F A)).det ≠ 0 := by rw [hL₀]; exact hG.det_ne (hS hA)
  refine ⟨A, hA, L, hL, hL₀, ?_⟩
  filter_upwards [ha.continuousAt.tendsto.eventually he,
    (continuous_id.matrix_det.continuousAt.comp hL.continuousAt).eventually_ne hdet] with B hB hd hm
  have ht : flat B ∈ MvPolynomial.zeroLocus ℂ (MvPolynomial.vanishingIdeal ℂ
      ((fun u => u ∘ Sum.inr) '' (graph F '' S))) := by
    intro q hq
    apply hm q
    rintro _ ⟨T, hT, rfl⟩
    exact hq _ ⟨graph F T, ⟨T, hT, rfl⟩, rfl⟩
  obtain ⟨hv, heq⟩ := hB ht
  have hv' : f (flat B) ∈ MvPolynomial.zeroLocus ℂ (MvPolynomial.vanishingIdeal ℂ (graph F '' G)) :=
    fun p hp => hv p (fun a ha => hp a (image_mono hS ha))
  obtain ⟨hg, hr⟩ := hF.mem_graph hG hv' hd
  exact ⟨hg, funext fun i => funext fun j => congrFun (hr.trans heq) (i, j)⟩

theorem exists_generic_lift (hF : RegularHom G F) (hG : RationalGroup G) {S : Set (Mat r)}
    (hS : S ⊆ G) (hp : (vanishing S).IsPrime) :
    ∃ A ∈ G, ∃ L : Mat s → Mat r, AnalyticAt ℂ L (F A) ∧ L (F A) = A ∧
      ∀ᶠ B in 𝓝 (F A), B ∈ affine (F '' S) → L B ∈ G ∧ F (L B) = B := by
  obtain ⟨A,hA,L,hL⟩ := hF.exists_generic_lift_mem hG hS hp
  exact ⟨A,hS hA,L,hL⟩

theorem exists_local_lift_of_subset (hF : RegularHom G F) (hG : RationalGroup G) {S : Set (Mat r)}
    (hS : S ⊆ G) (hp : (vanishing S).IsPrime)
    (hH : RationalGroup H) (hm : MapsTo F G H) (hd : H ⊆ affine (F '' S)) :
    ∃ L : Mat s → Mat r, AnalyticAt ℂ L 1 ∧ L 1 = 1 ∧
      ∀ᶠ B in 𝓝 1, B ∈ H → L B ∈ G ∧ F (L B) = B := by
  obtain ⟨A, hA, f, hf, hf₀, he⟩ := hF.exists_generic_lift hG hS hp
  obtain ⟨B, hB, _, hBA⟩ := hG.inverse_mem A hA
  let g := fun T => F A * T
  let L := fun T => B * f (g T)
  have hg : AnalyticAt ℂ g 1 := (LinearMap.toContinuousLinearMap (LinearMap.mulLeft ℂ (F A))).analyticAt _
  have hg₀ : g 1 = F A := mul_one _
  have hL : AnalyticAt ℂ L 1 := ((LinearMap.toContinuousLinearMap (LinearMap.mulLeft ℂ B)).analyticAt _).comp
    (hf.comp_of_eq hg hg₀)
  refine ⟨L, hL, by simp only [L, hg₀, hf₀, hBA], ?_⟩
  have ht : Tendsto g (𝓝 1) (𝓝 (F A)) := by simpa only [hg₀] using hg.continuousAt.tendsto
  filter_upwards [ht.eventually he] with T h hT
  obtain ⟨hu, heq⟩ := h (hd (hH.mul_mem _ (hm hA) _ hT))
  refine ⟨hG.mul_mem _ hB _ hu, ?_⟩
  change F (B * f (g T)) = T
  rw [hF.mul B hB _ hu, heq, show g T = F A * T from rfl,
    ← mul_assoc, ← hF.mul B hB A hA, hBA, hF.one, one_mul]

theorem exists_local_lift (hF : RegularHom G F) (hG : RationalGroup G) (hp : (vanishing G).IsPrime)
    (hH : RationalGroup H) (hm : MapsTo F G H) (hd : H ⊆ affine (F '' G)) :
    ∃ L : Mat s → Mat r, AnalyticAt ℂ L 1 ∧ L 1 = 1 ∧
      ∀ᶠ B in 𝓝 1, B ∈ H → L B ∈ G ∧ F (L B) = B :=
  hF.exists_local_lift_of_subset hG Subset.rfl hp hH hm hd

theorem surjOn_of_local_lift (hF : RegularHom G F) (hG : RationalGroup G) (hH : RationalGroup H)
    (hc : IsPreconnected H) {L : Mat s → Mat r} (he : ∀ᶠ B in 𝓝 1, B ∈ H → L B ∈ G ∧ F (L B) = B) :
    SurjOn F G H := by
  haveI : PreconnectedSpace H := Subtype.preconnectedSpace hc
  have hl : IsLocallyConstant (fun B : H => B.val ∈ F '' G) := by
    refine (IsLocallyConstant.iff_eventually_eq _).mpr fun B => ?_
    obtain ⟨D, hD, hBD, hDB⟩ := hH.inverse_mem B.val B.property
    have ht : Tendsto (fun y : H => D * y.val) (𝓝 B) (𝓝 1) := by
      simpa only [hDB] using (show Continuous (fun y : H => D * y.val) by fun_prop).tendsto B
    filter_upwards [ht.eventually he] with y hy
    obtain ⟨hT, hproj⟩ := hy (hH.mul_mem _ hD _ y.property)
    let T := L (D * y.val)
    have hBT : B.val * F T = y.val := by rw [hproj, ← mul_assoc, hBD, one_mul]
    apply propext
    constructor
    · rintro ⟨A, hA, ha⟩
      obtain ⟨R, hR, hTR, _⟩ := hG.inverse_mem T hT
      refine ⟨A * R, hG.mul_mem _ hA _ hR, ?_⟩
      rw [hF.mul A hA R hR, ha, ← hBT, mul_assoc, ← hF.mul T hT R hR, hTR, hF.one, mul_one]
    · rintro ⟨A, hA, ha⟩
      exact ⟨A * T, hG.mul_mem _ hA _ hT, by rw [hF.mul A hA T hT, ha, hBT]⟩
  intro B hB
  exact (hl.apply_eq_of_preconnectedSpace ⟨B, hB⟩ ⟨1, hH.one_mem⟩).mpr ⟨1, hG.one_mem, hF.one⟩

end ZilberPink.Coordinates.RegularHom
