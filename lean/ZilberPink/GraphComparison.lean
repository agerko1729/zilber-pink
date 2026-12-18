import ZilberPink.ArithmeticComparison
import ZilberPink.ClosureFlagBound
import ZilberPink.MarkedDescent
import ZilberPink.SampleCorrection

/-!
# Applying the two graph comparisons (§8.1–2)

On the ordinary graph use marked descent and the inclusion of
the Lie algebra of a rational group in the marking directions.
At finite precision the affine linear system must model the
tangent directions. We derive the independent directions by
correction. Membership in the specified flag loci and the
existence of the graph germs themselves are external inputs.
-/

namespace ZilberPink.Coordinates.Variation.MarkedGraph

open Filter Precision
open scoped Topology

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ}
    {M : ProjectiveModel X n} {V : Variation M r}
    {Z Y : Subvariety X} (q : V.MarkedGraph Y)

/-- A countable collection of orbit closures of marked points of Z.
The condition on the germ is insensitive to the flag frame. -/
def InClosures (Z : Subvariety X) : Prop :=
  ∃ (I : Type) (_ : Countable I) (j y : I → X),
    (∀ l, y l ∈ V.patch (j l)) ∧ (∀ l, y l ∈ (Z : Set X)) ∧
    ∀ᶠ t in 𝓝 0, ∃ l, (q.Ψ t)⁻¹ * q.S (q.p t) ∈
      frameClosure (orbitFrames V.label (V.markedGroup (j l) (y l)) (V.H (j l) (y l)))

theorem flagBound (hc : q.InClosures Z) : q.FlagBound Z := by
  obtain ⟨I, hI, j, y, hy, hZ, h⟩ := hc
  letI := hI
  exact V.flag_bound_of_orbitClosures j y hy hZ q.mem q.frame.analytic
    q.frame.flags.self_of_nhds.2 q.holomorphic q.center q.marking q.identity h

/-- Ordinary descent for the larger group, without changing the
marking of the limiting flag. -/
theorem lifts_of_limit {L : Filter ℕ} [L.NeBot] {t : ℕ → X}
    (hM : M.StableOverAlgebraics) (hc : AnalyticCover M (Y : Set X))
    (hs : ∀ m k K, (V.tensorVariation m k).BoundedSheetAlternative Y q.i (q.base 0) K)
    (he : M.arithmeticClosure {q.base 0} = (Y : Set X))
    (hj : ∀ᶠ a in L, M.rep (t a) q.j ≠ 0)
    (ht : Tendsto (M.chart q.j ∘ t) L (𝓝 (M.chart q.j (q.base 0))))
    (ha : ∀ᶠ a in L, M.AlgebraicPoint (t a)) {G : Set (Mat r)} (hG : RationalGroup G)
    (hg : ∀ᶠ a in L, t a ∈ (Y : Set X) ∧ t a ∈ V.patch q.i ∧ V.markedGroup q.i (t a) ⊆ G)
    (hl : lieSpace hG ≤ (tangentMap q.Ψ).range) : q.Lifts := by
  obtain ⟨y, hy, hi, hp, hle, _, _, hr⟩ := V.marked_descent hM hc q.mem hs he
    q.chart.self_of_nhds hj ht ha hG hg
  refine ⟨y, hy, hi, hp, hr, ?_⟩
  intro T hT
  obtain ⟨v, hv⟩ := hl (lieSpace_mono _ _ hle hT)
  change tangent q.Ψ v = T at hv
  exact ⟨v, by rw [hv, sub_self]; exact Submodule.zero_mem _⟩

omit [IrreducibleSpace X] in
/-- Graph directions along an immersed analytic source,
in the marking where the comparison is the identity. -/
theorem directions_of_graph {k : ℕ} {u : Vec k → Vec q.t} (ha : AnalyticAt ℂ u 0)
    (hu : u 0 = 0) (hid : ∀ᶠ v in 𝓝 0, q.Ψ (u v) = 1)
    (hi : Function.Injective (fderiv ℂ (q.p ∘ u) 0)) : q.Directions k := by
  let b := Pi.basisFun ℂ (Fin k)
  let c := fun i => fderiv ℂ u 0 (b i)
  have he := fderiv_comp 0 (hu ▸ q.holomorphic.differentiableAt) ha.differentiableAt
  rw [hu] at he
  refine ⟨c, ?_, ?_⟩
  · have h := b.linearIndependent.map'
      (fderiv ℂ (q.p ∘ u) 0).toLinearMap (LinearMap.ker_eq_bot.mpr hi)
    rw [he] at h
    exact h
  · intro i
    suffices tangent q.Ψ (c i) = 0 by rw [this]; exact Submodule.zero_mem _
    ext l m
    let e := fun v => q.Ψ v l m
    have hd : DifferentiableAt ℂ e (u 0) := by rw [hu]; exact (q.marking l m).differentiableAt
    have ht := fderiv_comp 0 hd ha.differentiableAt
    have hv : e ∘ u =ᶠ[𝓝 0] fun _ => (1 : Mat r) l m :=
      hid.mono fun _ h => congrArg (fun T => T l m) h
    rw [hu, hv.fderiv_eq, fderiv_const_apply] at ht
    exact DFunLike.congr_fun ht.symm (b i)

variable {I J S : Type} [Fintype I] [Fintype J] [Fintype S]

/-- Every affine kernel vector lifts to the graph chart with
the same projected coordinates. The marking must preserve
the central flag to first order in that direction. -/
def KernelLifts (A : Matrix J I ℂ) (P : Matrix S I ℂ) : Prop :=
  ∃ π : Vec q.s →ₗ[ℂ] (S → ℂ), ∀ w, A.mulVec w = 0 → ∃ v,
    π (fderiv ℂ q.p 0 v) = P.mulVec w ∧
      tangent q.Ψ v ∈ parabolicSpace V.label (V.H q.i (q.base 0))

omit [IrreducibleSpace X] [Fintype J] [Fintype S] in
theorem directions_of_matrix {k : ℕ} {A : Matrix J I ℂ} {P : Matrix S I ℂ}
    (h : q.KernelLifts A P) (W : Matrix I (Fin k) ℂ)
    (hW : A * W = 0) (hi : LinearIndependent ℂ (P * W).col) : q.Directions k := by
  obtain ⟨π, hl⟩ := h
  have hz (i : Fin k) : A.mulVec (W.col i) = 0 :=
    congrArg (fun E : Matrix J (Fin k) ℂ => E.col i) hW
  choose c he hc using fun i => hl (W.col i) (hz i)
  refine ⟨c, ?_, hc⟩
  apply LinearIndependent.of_comp π
  have he' : π ∘ (fun i => fderiv ℂ q.p 0 (c i)) = (P * W).col := funext he
  rwa [he']

/-- Finite-precision comparison in fixed affine dimensions. No
uniformity of the dimensions of the analytic charts is required. -/
theorem eventually_comparison {k : ℕ} {L : Ultrafilter ℕ} {u : ℕ → ℕ} {g : ℝ}
    {F : ℕ → Matrix J I (MvPolynomial I ℂ)} {x z : ℕ → I → ℂ}
    {v : ℕ → Matrix I (Fin k) ℂ} {P : ℕ → Matrix S I ℂ} {Q : ℕ → Matrix (Fin k) S ℂ}
    (hs : Samples L u g x v) (hu : 0 ≤ g ∧ Tendsto u (L : Filter ℕ) atTop)
    (hd : ∀ i, Negligible L u g (fun n => x n i - z n i)) (hz : Gap L u g z)
    (hF : LowMatrix L u F) (hr : SampleRows L u F x z v)
    (hP : ∀ i j, Moderate L u g (fun n => P n i j))
    (hQ : ∀ i j, Moderate L u g (fun n => Q n i j))
    (hinv : ∀ᶠ n in (L : Filter ℕ), Q n * (P n * v n) = 1)
    (Z Y : ℕ → Subvariety X)
    (hg : ∀ᶠ n in (L : Filter ℕ), (Order.height (Z n)).toNat = k ∧
      ∃ q : V.MarkedGraph (Y n), q.Lifts ∧ q.FlagBound (Z n) ∧
        q.KernelLifts (systemAt F z n) (P n)) :
    ∀ᶠ n in (L : Filter ℕ), Nonempty (V.ComparisonGerm (Z n) (Y n)) := by
  obtain ⟨W, hW, _, hi⟩ := hs.correct hu hd hz hF hr hP hQ hinv
  filter_upwards [hi, hg] with n hn h
  obtain ⟨he, q, hl, hb, hk⟩ := h
  have hdir := q.directions_of_matrix hk (W n) (hW n) hn
  rw [← he] at hdir
  exact ⟨⟨q, hl, hdir, hb⟩⟩

end ZilberPink.Coordinates.Variation.MarkedGraph
