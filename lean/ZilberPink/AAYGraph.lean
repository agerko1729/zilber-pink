import ZilberPink.AAYRank
import ZilberPink.AAVGraph
import ZilberPink.AARDisplaced

/-!
# Lifting an affine representative to the comparison graph

The logarithm vanishes precisely when the comparison matrix
equals the given frame. A low matrix computes its restricted
differential after an injective change of coordinates.
-/

namespace ZilberPink.Coordinates.Variation.ArithmeticPatch

open Filter Precision Separation Tensor MvPolynomial
open scoped Topology
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r d : ℕ} {M : ProjectiveModel X n}
    {V : Variation M r} {x : X} {L : M.ImmersedPlot (whole X) x d} (D : V.ArithmeticPatch L)

local notation "ν" => n+r*r
local notation "π" => FrameTuple.base n r
local notation "b" => L.g ∘ L.q ∘ π

open scoped Matrix.Norms.Frobenius

variable {I : Ultrafilter ℕ} {u : ℕ → ℕ} {g : ℝ} {y : ℕ → X} {z : ℕ → Vec (n+r*r)}

theorem near_marking_eq_one : ∀ᶠ w in 𝓝 (D.graph x), D.marking w = 1 ↔ D.lift (π w) = w := by
  filter_upwards [D.near_marking_mul] with w hw
  constructor
  · intro h
    change FrameTuple.pack (π w) (D.comparisonFrame w) = w
    rw [h,mul_one] at hw
    rw [hw.2,FrameTuple.pack_base_matrix]
  · intro h
    have he : D.comparisonFrame w = FrameTuple.matrix n r w := by
      simpa only [lift,FrameTuple.matrix_pack,comparisonFrame,Function.comp_apply,parameter]
        using congrArg (FrameTuple.matrix n r) h
    change (D.comparisonFrame w)⁻¹ * FrameTuple.matrix n r w = 1
    rw [← he,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hw.1)]

theorem Representative.exists_on_graph {D : V.ArithmeticPatch L} (P : D.Representative I u g y z)
    (hs : M.Smooth) (hM : M.StableOverAlgebraics) (hu : 0 ≤ g ∧ Tendsto u (I : Filter ℕ) atTop)
    (hy : Tendsto (M.point ∘ y) (I : Filter ℕ) (𝓝 (M.point x))) (hr : P.RankBound) (hc : P.Contained) :
    ∃ v : ℕ → Vec n, Nonempty (D.Representative I u g y (D.lift ∘ v)) := by
  obtain ⟨K⟩ := exists_groupLog V.weight V.label
  obtain ⟨A,R,hA,hR,hfac⟩ := D.logarithmic_factor K hu.2
  have h := hfac P.N (P.limit hu hy) (D.residue_represents hM hu hy P.close P.gap P.N)
  have ht : Tendsto (D.graph ∘ y) (I : Filter ℕ) (𝓝 (D.graph x)) := D.germAnalytic_graph.continuousAt.tendsto.comp hy
  have hzero : ∀ᶠ a in (I : Filter ℕ), D.logMark K ((D.graph ∘ y) a) = 0 := by
    filter_upwards [ht.eventually D.near_marking_eq_one] with a ha
    have he := ha.mpr (congrArg D.lift (FrameTuple.base_pack _ _))
    rw [logMark,Function.comp_apply,he,K.identity]
  obtain ⟨w,hw,hg,he⟩ := P.N.exists_gap_graph_of_close hu P.gap ht P.close (D.logMark_analytic K)
    hzero hA hR h (P.logMark_surjective K hs hM hu hy hr hc)
  let v := π ∘ w
  have hw' := tendsto_of_negligible_coords hu ht hw
  have hv : w =ᶠ[(I : Filter ℕ)] D.lift ∘ v := by
    filter_upwards [he,hw'.eventually (D.exp_logMark K),hw'.eventually D.near_marking_eq_one] with a ha hi hh
    rw [ha,NormedSpace.exp_zero] at hi
    exact (hh.mp hi.symm).symm
  refine ⟨v,D.representative_of_gap hM hu hy (fun i => (hw i).congr ?_) ?_⟩
  · exact hv.mono fun a ha => congrArg (D.graph (y a) i - ·) (congrFun ha i)
  · intro f hf hn
    have heval : (fun a => eval (w a) (f a)) =ᶠ[(I : Filter ℕ)] fun a => eval ((D.lift ∘ v) a) (f a) :=
      hv.mono fun a ha => congrArg (fun t => eval t (f a)) ha
    exact (heval.symm.trans (hg f hf (hn.congr heval.symm)))

theorem Representative.on_graph {D : V.ArithmeticPatch L} {v : ℕ → Vec n} (P : D.Representative I u g y (D.lift ∘ v))
    (hs : M.Smooth) (hM : M.StableOverAlgebraics) (hu : 0 ≤ g ∧ Tendsto u (I : Filter ℕ) atTop)
    (hy : Tendsto (M.point ∘ y) (I : Filter ℕ) (𝓝 (M.point x))) (hr : P.RankBound) (hc : P.Contained) :
    D.HasDisplacedLie I u g y := by
  have hp (a) : π ((D.lift ∘ v) a) = v a := FrameTuple.base_pack _ _
  have he : b ∘ (D.lift ∘ v) = L.g ∘ L.q ∘ v := funext fun a => congrArg (L.g ∘ L.q) (hp a)
  have hm : ∀ᶠ a in (I : Filter ℕ), D.marking ((D.lift ∘ v) a) = 1 := by
    filter_upwards [(P.limit hu hy).eventually D.near_marking_eq_one] with a ha
    exact ha.mpr (congrArg D.lift (hp a))
  refine ⟨v,?_⟩
  dsimp only
  rw [← he]
  refine ⟨(P.chart hM hu hy).mono (fun a h => h.trans (hp a)),P.close,P.gap,P.N,P.B,?_⟩
  exact (P.lie_eq_image hs hM hu hy hr hc hm).mono fun _ h => h.subset


end
end ZilberPink.Coordinates.Variation.ArithmeticPatch
