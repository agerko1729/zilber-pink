import ZilberPink.ArithmeticFlagBound
import ZilberPink.GraphComparison
import ZilberPink.MarkingSystem
import ZilberPink.NormalizerDescent

/-!
# Ordinary graph comparison using a normalizer (§8.1–2)

At the center, use integral tests for the flag of the point
group. To obtain the lower bound we need only representatives
of the generic Lie directions modulo the flag stabilizer.
Neither argument uses a dimension theorem for algebraic groups.
The arithmetic approximation by points with a Lie bound is an
input, as is existence of the generic graph chart.
-/

namespace ZilberPink.Coordinates

open Filter
open scoped Topology

variable {d r : ℕ} {F : Vec d → Mat r}

theorem RelationsPersist.integral (h : RelationsPersist F)
    (p : MvPolynomial (Fin r × Fin r) ℤ)
    (hp : MvPolynomial.eval₂ (Int.castRingHom ℂ) (fun ij => F 0 ij.1 ij.2) p = 0) :
    ∀ᶠ z in 𝓝 (0 : Vec d),
      MvPolynomial.eval₂ (Int.castRingHom ℂ) (fun ij => F z ij.1 ij.2) p = 0 := by
  have he : (algebraMap ℚ ℂ).comp (Int.castRingHom ℚ) = Int.castRingHom ℂ := by ext; simp
  have hm := h (MvPolynomial.map (Int.castRingHom ℚ) p)
  simp only [MvPolynomial.eval₂_map, he] at hm
  exact hm hp

theorem RelationsPersist.eventually_arithmeticFrameClosure (h : RelationsPersist F)
    (hd : ∀ᶠ z in 𝓝 0, (F z).det ≠ 0) {S : Set (Mat r)} (hc : F 0 ∈ S) :
    ∀ᶠ z in 𝓝 0, F z ∈ arithmeticFrameClosure S := by
  let K := fun z => RingHom.ker (MvPolynomial.eval₂Hom (Int.castRingHom ℂ)
    (fun ij : Fin r × Fin r => F z ij.1 ij.2))
  obtain ⟨E, he⟩ : (K 0).FG := IsNoetherian.noetherian _
  have hv : ∀ᶠ z in 𝓝 0, ∀ p ∈ E, p ∈ K z := (eventually_all_finset E).mpr fun p hp =>
    h.integral p (show p ∈ K 0 from he ▸ Ideal.subset_span hp)
  filter_upwards [hd, hv] with z hz hv
  have hle : K 0 ≤ K z := by rw [← he]; exact Ideal.span_le.mpr hv
  exact ⟨hz, fun p hp => hle (hp _ hc)⟩

namespace Variation.MarkedGraph

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X]
  {n : ℕ} {M : ProjectiveModel X n} {V : Variation M r} {Z Y : Subvariety X}
  (q : V.MarkedGraph Y)

noncomputable def flagFrame (t : Vec q.t) : Mat r := (q.Ψ t)⁻¹ * q.S (q.p t)

/-- For the upper bound, the orbit of the group at the center
suffices. It can be smaller than the generic group of Z. -/
theorem flagBound_of_generic (hz : q.base 0 ∈ (Z : Set X))
    (hg : RelationsPersist q.flagFrame) : q.FlagBound Z := by
  have he : q.flagFrame 0 = q.S 0 := by simp [flagFrame, q.identity, q.center]
  have ha : ∀ i j, AnalyticAt ℂ (fun t => q.flagFrame t i j) 0 :=
    analytic_mul_frame (analytic_inverse_frame q.marking (by simp [q.identity]))
      (fun i j => (q.frame.analytic i j).comp_of_eq q.holomorphic q.center)
  have ht := q.frame.flags.self_of_nhds
  have hd : (q.flagFrame 0).det ≠ 0 := by rw [he]; exact ht.1
  let G := V.markedGroup q.i (q.base 0)
  have hc : q.flagFrame 0 ∈ orbitFrames V.label G (V.H q.i (q.base 0)) := by
    refine ⟨hd, 1, (V.markedGroup_rational q.mem).one_mem, ?_⟩
    rw [he, one_mul]
    exact ht.2
  have hv := hg.eventually_arithmeticFrameClosure
    ((analytic_det_frame ha).continuousAt.eventually_ne hd) hc
  exact V.flag_bound_of_arithmeticOrbitClosures (fun _ : Unit => q.i) (fun _ => q.base 0)
    (fun _ => q.mem) (fun _ => hz) q.mem q.frame.analytic ht.2 q.holomorphic q.center
    q.marking q.identity (hv.mono fun _ h => ⟨(), h⟩)

/-- Geometric data for the ordinary comparison. The last three
conditions on the approximating points are imposed in the
original marking. -/
structure OrdinaryInput (Z : Subvariety X) : Prop where
  point : q.base 0 ∈ (Z : Set X)
  generic : M.arithmeticClosure {q.base 0} = (Y : Set X)
  flag : RelationsPersist q.flagFrame
  form : RelationsPersist (markingMatrix q.Ψ)
  graph : ∃ u : Vec (Order.height Z).toNat → Vec q.t,
    AnalyticAt ℂ u 0 ∧ u 0 = 0 ∧ (∀ᶠ v in 𝓝 0, q.Ψ (u v) = 1) ∧
      (∀ᶠ v in 𝓝 0, q.base (q.p (u v)) ∈ (Z : Set X)) ∧
      Function.Injective (fderiv ℂ (q.p ∘ u) 0)
  sheet : ∀ m k K, (V.tensorVariation m k).BoundedSheetAlternative Y q.i (q.base 0) K
  approx : ∃ t : ℕ → X,
    (∀ᶠ i in atTop, M.rep (t i) q.j ≠ 0) ∧
    Tendsto (M.chart q.j ∘ t) atTop (𝓝 (M.chart q.j (q.base 0))) ∧
    (∀ᶠ i in atTop, M.AlgebraicPoint (t i)) ∧ (∀ᶠ i in atTop, t i ∈ (Y : Set X)) ∧
    ∀ᶠ i in atTop, lie (V.markedGroup q.i (t i)) ⊆ ((tangentMap q.Ψ).range : Set (Mat r))

theorem ordinary (hs : M.SmoothOfDim d) (hM : M.StableOverAlgebraics)
    (hc : AnalyticCover M (Y : Set X)) (hq : q.OrdinaryInput Z) :
    Nonempty (V.ComparisonGerm Z Y) := by
  obtain ⟨t, hj, ht, ha, hy, hl⟩ := hq.approx
  obtain ⟨u, hu, hu₀, hid, _, hi⟩ := hq.graph
  refine ⟨⟨q, ?_, q.directions_of_graph hu hu₀ hid hi, q.flagBound_of_generic hq.point hq.flag⟩⟩
  apply q.lifts_of_lie_limit hs hM hc hq.sheet hq.generic hj ht ha hy
    (rationalCore_bracket_of_generic q.identity q.marking hq.form) hl
  intro A hA
  obtain ⟨v, hv⟩ := rationalCore_le _ hA
  change tangent q.Ψ v = A at hv
  exact ⟨v, by rw [hv, sub_self]; exact Submodule.zero_mem _⟩

end Variation.MarkedGraph
end ZilberPink.Coordinates
