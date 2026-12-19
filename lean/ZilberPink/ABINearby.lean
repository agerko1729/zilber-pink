import ZilberPink.ABIAuxiliary

/-!
# Testing actual jet estimates near a representative

The degree and order are held fixed in each test. No gap
or choice of the same implicit coordinates is required at
the auxiliary point. The constant is common to all tests.
-/

namespace ZilberPink.Precision.Locus.Chart

open Filter Coordinates MvPolynomial Separation
open scoped Topology Matrix.Norms.Frobenius

variable {n : ℕ} {s : Finset (Fin n)} {p : PolyField n} {x : Vec n} (C : Chart s p x)

theorem nearby_same_equations (hz : ∀ i ∈ s, eval x (p i) = 0) :
    ∀ᶠ w in 𝓝 x, w ∈ PrimeChart.locus C.prime →
      (∀ i ∈ s, eval w (p i) = 0) ∧ ∃ A : Chart s p w, A.prime = C.prime := by
  have hd : eval x (jac p).det ≠ 0 := by rw [RingHom.map_det]; exact C.det
  filter_upwards [(jac p).det.continuous_eval.continuousAt.eventually_ne hd] with w hd hw
  rw [RingHom.map_det] at hd
  obtain ⟨A⟩ := exists_chart s (show (atPoint p w).det ≠ 0 from hd)
  have hh (i) (hi : i ∈ s) := hw _ (C.row_mem hz hi)
  have hle := A.prime_le hh hw fun _ hi => C.row_mem hz hi
  exact ⟨hh,A,le_antisymm hle (C.prime_le hz (fun _ h => C.center_mem _ (hle h)) fun _ h => A.row_mem hh h)⟩

theorem weight_eq {t : Finset (Fin n)} {q : PolyField n} {r : ℕ} (B : Chart t q x)
    (hz : ∀ i ∈ s, eval x (p i) = 0) (hz' : ∀ i ∈ t, eval x (q i) = 0) (he : C.prime = B.prime)
    (φ : Vec n → Mat r) (G : Set (Mat r)) (l k : ℕ) :
    Jets.weight (Jets.pullback G l (φ ∘ C.c)) k = Jets.weight (Jets.pullback G l (φ ∘ B.c)) k := by
  unfold Jets.weight
  exact Finset.sum_congr rfl fun j _ => by rw [C.vanishing_eq B hz hz' he]

end ZilberPink.Precision.Locus.Chart

namespace ZilberPink.Coordinates.Variation.ArithmeticPatch.Representative

open Filter Precision Separation MvPolynomial
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r d : ℕ} {M : ProjectiveModel X n}
    {V : Variation M r} {x : X} {L : M.ImmersedPlot (whole X) x d} {D : V.ArithmeticPatch L}
    {I : Ultrafilter ℕ} {u : ℕ → ℕ} {g : ℝ} {y : ℕ → X} {z : ℕ → Vec (n+r*r)}
    (P : D.Representative I u g y z) (hs : M.Smooth) (hM : M.StableOverAlgebraics)
    (hu : 0 ≤ g ∧ Tendsto u (I : Filter ℕ) atTop)
    (hy : Tendsto (M.point ∘ y) (I : Filter ℕ) (𝓝 (M.point x))) (hc : P.Contained)

local notation "ν" => n+r*r

private theorem weight_probe {a : ℕ} {R : Jets.Rows n r} {w : Vec ν}
    (hG : RationalGroup (P.jetGroup a)) (hwm : w ∈ PrimeChart.locus (P.N.prime a))
    (B : Locus.Chart P.N.s (P.N.p a) w) (hk : R.On B.c (D.marking ∘ B.c))
    (hm : ∀ᶠ t in 𝓝 0, D.marking (B.c t) ∈ P.jetGroup a) (l k : ℕ)
    (hmin : ∀ b : Jets.Probe P.N.s P.N.p R, P.Auxiliary a b →
      Jets.weight (Jets.pullback (P.jetGroup a) l (P.jetMap a)) k ≤ Jets.weight (Jets.pullback (P.jetGroup a) l b.φ) k) :
    Jets.weight (Jets.pullback (P.jetGroup a) l (P.jetMap a)) k ≤
      Jets.weight (Jets.pullback (P.jetGroup a) l (D.marking ∘ B.c)) k := by
  let b : Jets.Probe P.N.s P.N.p R := ⟨a,w,B,D.marking ∘ B.c,hk⟩
  exact hmin b ⟨rfl,hwm,hm.mono fun _ h => hG.mul_mem _ (hG.inv_mem h) _ hm.self_of_nhds⟩

include hs hM hu hy hc in
theorem jet_weight_near (l k : ℕ) :
    ∀ᶠ a in (I : Filter ℕ), ∀ᶠ w in 𝓝 (z a), ∀ (s : Finset (Fin ν)) (p : PolyField ν) (C : Locus.Chart s p w),
      (∀ i ∈ s, eval w (p i) = 0) → C.prime = P.N.prime a →
        Jets.weight (Jets.pullback (P.jetGroup a) l (P.jetMap a)) k ≤
          Jets.weight (Jets.pullback (P.jetGroup a) l (D.marking ∘ C.c)) k := by
  obtain ⟨R,hR⟩ := Jets.exists_rows D
  have hR' : P.ValidRows R := by
    filter_upwards [P.valid_charts hM hu hy hc R hR,P.N.system.zero] with a h hz
    exact (h _ _ (P.N.chart a) hz rfl).1
  filter_upwards [P.jet_weight_min hs hM hu hy hc hR' l k,(P.limit hu hy).eventually hR.eventually_nhds,
    P.N.system.zero,P.jetGroup_dimension hs hM hu hy,D.residue_represents hM hu hy P.close P.gap P.N,hc]
    with a hmin hR hz hG hbase hc
  obtain ⟨hG,_⟩ := hG
  filter_upwards [hR,(P.N.chart a).nearby_same_equations hz,hbase.eventually_nhds,hc.eventually_nhds]
    with w hR hw hbase hc s p C hp he
  have hwm : w ∈ PrimeChart.locus (P.N.prime a) := he ▸ C.center_mem
  obtain ⟨h₀,B,hB⟩ := hw hwm
  have ht : Tendsto B.c (𝓝 0) (𝓝 w) := by simpa only [B.center] using B.analytic.continuousAt.tendsto
  have hh : ∀ᶠ t in 𝓝 0, B.c t ∈ PrimeChart.locus (P.N.prime a) := by
    rw [show P.N.prime a = B.prime from hB.symm]
    exact B.eventually_locus h₀
  have hk := hR _ _ B.center B.analytic (((ht.eventually hbase).and hh).mono fun _ h => h.1 h.2)
  have hm : ∀ᶠ t in 𝓝 0, D.marking (B.c t) ∈ P.jetGroup a := ((ht.eventually hc).and hh).mono fun _ h => h.1 h.2
  have hv := weight_probe P hG hwm B hk hm l k hmin
  rw [← B.weight_eq C h₀ hp (hB.trans he.symm) D.marking (P.jetGroup a) l k]
  exact hv

def HasNearbyBounds : Prop :=
  ∃ C : ℝ, ∀ l k : ℕ, 0 < l → 0 < k → ∀ᶠ a in (I : Filter ℕ), ∃ᶠ w in 𝓝 (z a),
    ∃ (s : Finset (Fin ν)) (p : PolyField ν) (B : Locus.Chart s p w),
      (∀ i ∈ s, eval w (p i) = 0) ∧ B.prime = P.N.prime a ∧ Jets.LinearBound C l k (P.jetGroup a) (D.marking ∘ B.c)

include hs hM hu hy hc in
theorem hasJetBounds_iff_nearby : D.HasJetBounds I u g y ↔ P.HasNearbyBounds := by
  rw [P.hasJetBounds_iff hs hM hu hy hc]
  constructor
  · rintro ⟨C,hC⟩
    refine ⟨C,fun l k hl hk => ?_⟩
    filter_upwards [P.N.system.zero,hC l k hl hk] with a hz h
    exact fun hh => hh.self_of_nhds ⟨_,_,P.N.chart a,hz,rfl,h⟩
  rintro ⟨C,hC⟩
  refine ⟨C,fun l k hl hk => ?_⟩
  filter_upwards [P.jet_weight_near hs hM hu hy hc l k,hC l k hl hk] with a h hC
  obtain ⟨w,⟨s,p,B,hz,he,hC⟩,h⟩ := (hC.and_eventually h).exists
  exact (Nat.cast_le.mpr (h s p B hz he)).trans hC

end
end ZilberPink.Coordinates.Variation.ArithmeticPatch.Representative
