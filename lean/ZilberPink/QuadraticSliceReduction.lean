import ZilberPink.QuadraticSliceHeight

/-!
# A punctured-line height input for the rational point test

The height estimate is uniform at one parameter over varying
punctures. The interior and escape tests remain on the original base.
-/

namespace ZilberPink.Coordinates

open Set Function Filter Precision AffinePrincipal
noncomputable section

namespace AffinePrincipal

variable {d : ℕ} {p : PrimeChart.Pol (d+1)} (hp : p ≠ 0) (ha : PrimeChart.ArithmeticProjection.Algebraic p)

include ha in
theorem exists_witness_origin :
    ∃ (q : region p) (m : ℕ), (∀ i, IsAlgebraic ℚ (q.val i)) ∧ ∀ (r : ℕ) (V : Variation (obj p hp).M r),
      V ∈ (obj p hp).movingTests r →
      let z := into p q
      AffineLine.UniformMovingHeight r m V.label (V.Q z) (V.H z z) (V.monodromyGroup z) →
        ∀ A, Chow.DefinedOverAlgebraics (obj p hp).M.chow A → V.HasPointHeightWitnesses A := by
  obtain ⟨q,m,hq,hb⟩ := exists_height_origin hp ha
  refine ⟨q,m,hq,?_⟩
  intro r V hV z h A hA
  obtain ⟨H,hH,hs⟩ := hb r V hV h
  apply Variation.HasPointHeightWitnesses.of_orbit_drop (stable p ha hp) hA
  refine ⟨H,hH,?_⟩
  filter_upwards [hs] with k hk Y hY _ x hx hc
  let Z := (obj p hp).M.pointsOf (fun _ => x) 0
  exact ⟨Z,mem_singleton _,V.domain_mono (show Z ≤ Y from singleton_subset_iff.mpr hx),hk x (hY.1.1 hx).2 hc⟩

end AffinePrincipal

theorem rationalPointTest_of_plane_heights
    (hh : ∀ r m a Q F G, AffineLine.UniformMovingHeight r m a Q F G)
    (hj : ∀ (d : ℕ) (q : RationalPolynomial (d+1)) (hq : q ≠ 0),
      let B := obj (rationalMap (d+1) q) (rationalMap_ne hq)
      ∀ (s : ℕ) (W : Variation B.M s), W ∈ B.movingRepresentatives s →
        ∀ A, Chow.DefinedOverAlgebraics B.M.chow A → W.HasDropJetPatches A ∧ B.MotionEscapeTest W A) :
    RationalPointTest := by
  apply RationalWholeTest.pointTest
  apply rationalWholeTest_iff_representatives.mpr
  intro d
  cases d with
  | zero =>
    intro q hq B r V hv
    have hp := (B.movingRepresentatives_subset _ hv).2.2.2.1
    have hd : sdim (whole B.X) = 0 := dimension (rationalMap 0 q) (rationalMap_ne hq)
    exact (not_lt_of_ge ((V.period_le_sdim _).trans_eq hd) hp).elim
  | succ d =>
    intro q hq B r V hv
    have hB : B.M.StableOverAlgebraics := stable _ (rationalMap_algebraic q) _
    obtain ⟨z,m,_,hm⟩ := exists_witness_origin (rationalMap_ne hq) (rationalMap_algebraic q)
    apply (V.arithmeticOptimaFinite_iff_drops hB).mp
    intro A hA
    obtain ⟨he,ht⟩ := hj d q hq r V hv A hA
    have hb := hm r V (B.movingRepresentatives_subset _ hv) (hh _ _ _ _ _ _) A hA
    exact (B.finite_descent_of_displaced_jets hB hA he hb ht).1

end
end ZilberPink.Coordinates
