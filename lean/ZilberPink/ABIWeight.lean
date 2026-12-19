import ZilberPink.ABIMeasure
import ZilberPink.ABIRecenter
import ZilberPink.ABISite

/-!
# Invariance of the order filtration dimensions on a residue

For each fixed polynomial degree and order the two jet
matrices have the same rank eventually. Identifying the
marked groups makes the quotient dimensions equal as well.
-/

namespace ZilberPink.Coordinates.Variation.ArithmeticPatch.Representative

open Filter Precision Module
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r d : ℕ} {M : ProjectiveModel X n}
    {V : Variation M r} {x : X} {L : M.ImmersedPlot (whole X) x d} {D : V.ArithmeticPatch L}
    {I : Ultrafilter ℕ} {u : ℕ → ℕ} {g : ℝ} {y : ℕ → X} {z w : ℕ → Vec (n+r*r)}
    (P : D.Representative I u g y z) (T : D.Representative I u g y w)
    (hs : M.Smooth) (hM : M.StableOverAlgebraics) (hu : 0 ≤ g ∧ Tendsto u (I : Filter ℕ) atTop)
    (hy : Tendsto (M.point ∘ y) (I : Filter ℕ) (𝓝 (M.point x))) (hc : P.Contained)

include hs hM hu hy hc in
theorem finrank_jet_eq (l j : ℕ) :
    ∀ᶠ a in (I : Filter ℕ),
      finrank ℂ (Jets.vanishing (Jets.pullback (P.jetGroup a) l (P.jetMap a)) j) =
      finrank ℂ (Jets.vanishing (Jets.pullback (T.jetGroup a) l (T.jetMap a)) j) := by
  obtain ⟨R,hR⟩ := Jets.exists_rows D
  have hc' := (P.contained_iff T hs hM hu hy).mp hc
  have he := P.N.eq_of_residue T.N hu (P.moderate hu hy) P.gap T.gap (P.close_to T hu)
  have hQ := P.N.recenter_prime T.N hu (P.moderate hu hy) P.gap (P.close_to T hu) he
  have hr := Jets.Probe.matrix_rank_eq (s := P.N.s) (R := R) P.N T.N hu.2 he P.N.system.low l j
  filter_upwards [hQ,hr,P.germGroup_eq T hM hu hy,P.jetGroup_dimension hs hM hu hy,
    P.valid_charts hM hu hy hc R hR,T.valid_charts hM hu hy hc' R hR,P.N.system.zero,T.N.system.zero]
    with a hQ hr hG hd hp ht hz hw
  obtain ⟨hz',C,he⟩ := hQ
  obtain ⟨hG',_⟩ := hd
  change P.jetGroup a = T.jetGroup a at hG
  obtain ⟨hP,ha,hm⟩ := hp _ _ (P.N.chart a) hz rfl
  obtain ⟨hT,ha',hm'⟩ := ht _ _ C hz' he
  let B : Jets.Probe P.N.s P.N.p R := ⟨a,z a,P.N.chart a,P.jetMap a,hP⟩
  let E : Jets.Probe P.N.s P.N.p R := ⟨a,w a,C,D.marking ∘ C.c,hT⟩
  have h₁ := B.matrix_rank hG' hm ha l j
  have h₂ := E.matrix_rank (hG ▸ hG') hm' ha' l j
  have hh := C.vanishing_eq (T.N.chart a) hz' hw he D.marking (T.jetGroup a) l j
  change Jets.vanishing (Jets.pullback (T.jetGroup a) l E.φ) j =
    Jets.vanishing (Jets.pullback (T.jetGroup a) l (T.jetMap a)) j at hh
  rw [hh,← hr B E rfl rfl rfl rfl,← hG] at h₂
  rw [← hG]
  exact Nat.add_left_cancel (h₁.trans h₂.symm)

include hs hM hu hy hc in
theorem jet_weight_eq (l k : ℕ) :
    ∀ᶠ a in (I : Filter ℕ), Jets.weight (Jets.pullback (P.jetGroup a) l (P.jetMap a)) k =
      Jets.weight (Jets.pullback (T.jetGroup a) l (T.jetMap a)) k := by
  filter_upwards [(eventually_all_finset (Finset.range k)).mpr (fun j _ => P.finrank_jet_eq T hs hM hu hy hc l (j+1))]
    with a h
  exact Finset.sum_congr rfl h

include hs hM hu hy hc in
theorem jet_linear_iff (l k : ℕ) :
    ∀ᶠ a in (I : Filter ℕ), ∀ C, Jets.LinearBound C l k (P.jetGroup a) (P.jetMap a) ↔
      Jets.LinearBound C l k (T.jetGroup a) (T.jetMap a) := by
  filter_upwards [P.jet_weight_eq T hs hM hu hy hc l k,P.germGroup_eq T hM hu hy] with a h he C
  change P.jetGroup a = T.jetGroup a at he
  unfold Jets.LinearBound
  rw [h,he]

include hs hM hu hy hc in
theorem hasJetBounds_iff : D.HasJetBounds I u g y ↔
    ∃ C : ℝ, ∀ l k : ℕ, 0 < l → 0 < k → ∀ᶠ a in (I : Filter ℕ), Jets.LinearBound C l k (P.jetGroup a) (P.jetMap a) := by
  constructor
  · rintro ⟨C,hC⟩
    refine ⟨C,fun l k hl hk => ?_⟩
    obtain ⟨w,T,hT⟩ := hC l k hl hk
    filter_upwards [P.jet_linear_iff T hs hM hu hy hc l k,hT] with a he h
    exact (he C).mpr h
  rintro ⟨C,hC⟩
  exact ⟨C,fun l k hl hk => ⟨z,P,hC l k hl hk⟩⟩

end
end ZilberPink.Coordinates.Variation.ArithmeticPatch.Representative
