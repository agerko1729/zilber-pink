import ZilberPink.ZOOrdinary
import ZilberPink.PatchComparison

/-!
# The ordinary comparison on an arithmetic patch

At the original center no height or gap hypothesis is imposed.
The displaced points are lifted by the comparison matrix of
this patch. Only the Lie inclusion on the low tangent space
at those points is used.
-/

namespace ZilberPink.Coordinates.Variation.ArithmeticPatch

open Filter Precision
open scoped Topology
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X]
    {n r d : ℕ} {M : ProjectiveModel X n} {V : Variation M r} {x : X}
    {L : M.ImmersedPlot (whole X) x d} (D : V.ArithmeticPatch L)

/-- The relative marking in the original, unshifted coordinates. -/
def marking (v : Vec (n+r*r)) : Mat r :=
  (D.c (L.q (FrameTuple.base n r v)))⁻¹ * FrameTuple.matrix n r v

theorem marking_eq {w : Vec n} (h : D.Shift (L.q w)) (hq : AnalyticAt ℂ L.q w) :
    (D.frameChart h hq).θ = D.marking := by
  funext v
  simp only [frameChart,add_sub_cancel,marking]

/-- The tangent image is evaluated in the Betti marking of the patch.
The component is the arithmetic low component of the displaced base. -/
def LowComparisonAt (w : Vec n) : Prop :=
  ∃ (U : Ultrafilter ℕ) (u : ℕ → ℕ) (g : ℝ) (v : ℕ → Vec n),
    let z := D.lift ∘ v
    let y := fun a => L.g (L.q (v a))
    letI := M.t1
    NearRepresentative U u g (D.lift w) z ∧
    (∀ᶠ a in (U : Filter ℕ), M.chart L.j (y a) = v a) ∧
    ∃ (N : Locus.MaximalSystem U u z)
      (B : ProjectiveModel.BaseLocus (M := M) U u L.j (fun a => ZilberPink.point (y a)) y),
      ∀ᶠ a in (U : Filter ℕ), ∀ T ∈ lie (V.germGroup (B.Y a) D.i (y a)), ∃ t,
        (Locus.atPoint (N.p a) (z a)).mulVec t ∈ Locus.free N.s ∧ derivativeAt D.marking (z a) t = T

omit [IrreducibleSpace X] in
private theorem adjust {U : Ultrafilter ℕ} {u : ℕ → ℕ} {j : Fin n} {a b : ℕ → X}
    {Z W : ℕ → Subvariety X} (B : ProjectiveModel.BaseLocus (M := M) U u j Z a)
    (he : b = a) (hw : W = Z) : ∃ C : ProjectiveModel.BaseLocus (M := M) U u j W b, C.Y = B.Y := by
  subst b
  subst W
  exact ⟨B,rfl⟩

theorem hasLowRepresentative {w : Vec n} (h : D.Shift (L.q w)) (hq : AnalyticAt ℂ L.q w)
    (hc : M.chart L.j ((D.frameChart h hq).base 0) = w) (hr : D.LowComparisonAt w) :
    (D.frameChart h hq).HasLowRepresentative := by
  letI := M.t1
  obtain ⟨U,u,g,v,hnear,hv,N,B,hB⟩ := hr
  let F := D.frameChart h hq
  let z := D.lift ∘ v
  let y := fun a => L.g (L.q (v a))
  have hb (a) : F.base (F.π (z a)) = y a := by
    simp only [F,frameChart,z,Function.comp_apply,lift,FrameTuple.base_pack,add_sub_cancel,y]
  have hi : ∀ᶠ a in (U : Filter ℕ), F.θ (z a) = 1 := by
    have hd : (FrameTuple.matrix n r (D.lift w)).det ≠ 0 := by
      simpa only [lift,FrameTuple.matrix_pack] using h.invertible
    have hc : ContinuousAt (FrameTuple.matrix n r) (D.lift w) :=
      continuousAt_pi.mpr fun i => continuousAt_pi.mpr fun j => (FrameTuple.analytic_matrix n r _ i j).continuousAt
    have hm : Continuous (fun T : Mat r => T.det) := continuous_id.matrix_det
    have ht : ∀ᶠ a in (U : Filter ℕ), (FrameTuple.matrix n r (z a)).det ≠ 0 :=
      hnear.tendsto.eventually ((hm.continuousAt.comp hc).eventually_ne hd)
    filter_upwards [ht] with a ha
    rw [show F.θ = D.marking from D.marking_eq h hq]
    simp only [marking,z,Function.comp_apply,lift,FrameTuple.base_pack,FrameTuple.matrix_pack] at ha ⊢
    exact Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr ha)
  have hcoords : ∀ᶠ a in (U : Filter ℕ), M.chart F.j (F.base (F.π (z a))) = FrameTuple.base n r (z a) := by
    filter_upwards [hv] with a ha
    rw [hb]
    exact ha.trans (FrameTuple.base_pack _ _).symm
  let e : F.NearGraph := ⟨U,u,g,z,hnear,Fin.castAddEmb (r*r),hc.trans (FrameTuple.base_pack _ _).symm,
    hcoords,hi⟩
  have he : e.y = y := funext hb
  have hb' : e.points = fun a => ZilberPink.point (y a) := funext fun a => congrArg ZilberPink.point (hb a)
  obtain ⟨C,hC⟩ := adjust B he hb'
  refine ⟨e,N,C,?_⟩
  change ∀ᶠ a in (U : Filter ℕ), ∀ T ∈ lie (V.germGroup (C.Y a) D.i (e.y a)), ∃ t,
    (Locus.atPoint (N.p a) (z a)).mulVec t ∈ Locus.free N.s ∧ derivativeAt F.θ (z a) t = T
  rw [hC,he,show F.θ = D.marking from D.marking_eq h hq]
  exact hB

variable (hM : M.StableOverAlgebraics) (Z : Subvariety X)

/-- Comparison is needed only over source points generic in the envelope. -/
def HasLowComparisons : Prop :=
  ∀ᶠ w in 𝓝 (M.chart L.j x), L.g (L.q w) ∈ (Z : Set X) → M.chart L.j (L.g (L.q w)) = w →
    M.arithmeticClosure {L.g (L.q w)} = (hM.envelope Z : Set X) → D.LowComparisonAt w

theorem hasRepresentatives_of_low (h : D.HasLowComparisons hM Z) : D.HasRepresentatives hM Z := by
  filter_upwards [h] with w hw h hq b hz hc he d C hp _
  have heq : (D.frameChart h hq).base 0 = L.g (L.q w) := congrArg L.g (add_zero _)
  have hl := hw (heq ▸ hz) (heq ▸ hc) (heq ▸ he)
  exact (D.hasLowRepresentative h hq hc hl).closure hM C hp he

theorem ordinary_of_low (T : M.ImmersedPlot Z x (Order.height Z).toNat)
    (hs : V.ClosedTensorOrbits ∨ sdim (hM.envelope Z) ≤ 1)
    (h : D.HasLowComparisons hM Z) :
    ∃ q : V.MarkedGraph (hM.envelope Z), q.OrdinaryInput Z :=
  D.ordinary hM Z T hs (D.hasRepresentatives_of_low hM Z h)

end
end ZilberPink.Coordinates.Variation.ArithmeticPatch
