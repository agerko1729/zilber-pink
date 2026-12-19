import ZilberPink.ZLPrecision
import ZilberPink.ZLLands

/-!
# Affine data for the low component comparison
-/

namespace ZilberPink.Coordinates.Variation

open Filter Precision Separation Tensor
open scoped Topology
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ}
    {M : ProjectiveModel X n} (V : Variation M r)

omit [IrreducibleSpace X] in
private theorem defaultFrame {m : ℕ} (z : Vec m) (Y : Subvariety X)
    (s : Finset (Fin m)) (p : PolyField m) :
    ∃ F : V.FrameChart z, F.LandsOn s p Y := by
  obtain ⟨y,hy⟩ := Y.isIrreducible.1
  obtain ⟨j,hj⟩ : ∃ j, M.rep y j ≠ 0 := by
    by_contra! h
    exact M.nonzero y (funext h)
  let f := fun _ : Vec 0 => y
  have hc : ∀ᶠ u in 𝓝 (0 : Vec 0), M.rep (f u) j ≠ 0 := .of_forall fun _ => hj
  have ha : AnalyticAt ℂ (M.chart j ∘ f) 0 := by
    change AnalyticAt ℂ (fun _ : Vec 0 => M.chart j y) 0
    exact analyticAt_const
  obtain ⟨S,hS⟩ := V.transversality y 0 f ⟨j,hc,ha⟩ (.of_forall fun _ => V.covers y)
  let F : V.FrameChart z := ⟨0,f,j,hc,ha,fun _ _ _ => Subsingleton.elim _ _,y,V.covers y,
    S,hS,fun _ => 0,rfl,analyticAt_const,fun _ => 1,rfl,fun _ _ => analyticAt_const⟩
  exact ⟨F,.of_forall fun _ _ => hy⟩

/-- Data measured on the original sample and the displaced representative.
Only the affine tangent tests depend on the selected low systems. -/
structure AffineInput (L : Ultrafilter ℕ) (u : ℕ → ℕ) (g : ℝ) (Z : ℕ → Subvariety X) where
  k : ℕ
  dim : ∀ᶠ a in (L : Filter ℕ), (Order.height (Z a)).toNat = k
  m : ℕ
  b : ℕ
  s : ℕ
  x : ℕ → Vec m
  z : ℕ → Vec m
  v : ℕ → Matrix (Fin m) (Fin k) ℂ
  sample : Samples L u g x v
  close : ∀ i, Negligible L u g (fun a => x a i - z a i)
  gap : Gap L u g z
  j : Fin n
  idx : Fin n ↪ Fin m
  y : ℕ → X
  base : M.BaseSamples L u g j Z y
  coords : ∀ᶠ a in (L : Filter ℕ), M.chart j (y a) = x a ∘ idx
  B : ProjectiveModel.BaseLocus (M := M) L u j Z y
  N : Locus.MaximalSystem L u z
  P : ℕ → Matrix (Fin s) (Fin m) ℂ
  Q : ℕ → Matrix (Fin k) (Fin s) ℂ
  projection : ∀ i j, Moderate L u g (fun a => P a i j)
  inverse : ∀ i j, Moderate L u g (fun a => Q a i j)
  left : ∀ᶠ a in (L : Filter ℕ), Q a * (P a * v a) = 1
  A : ℕ → Matrix (Fin b) (Fin m) (JetRing m)
  low : LowMatrix L u A
  horizontal : ∀ᶠ a in (L : Filter ℕ), systemAt A x a * v a = 0
  F : ∀ a, V.FrameChart (z a)
  recovers : ∀ᶠ a in (L : Filter ℕ), (F a).RecoversBase idx j
  lifts : ∀ᶠ a in (L : Filter ℕ), (F a).AffineLifts N.s (N.p a) (B.Y a)
  rows : ∀ᶠ a in (L : Filter ℕ), (F a).AffineRows N.s (N.p a) (systemAt A z a) (P a)
  R : ℕ → Matrix (Fin r) (Fin r) ℚ
  H : ℕ → Mat r
  polarized : ∀ a, Polarized V.weight V.label (R a) (H a)
  height : ∀ᶠ a in (L : Filter ℕ), pointBasisHeight V.weight V.label (H a) ≤ u a
  rank : ∀ᶠ a in (L : Filter ℕ), Filtered.rank (parabolicSpace V.label (H a))
    (lieSpace (rational_pointGroup V.weight V.label (H a) (polarized a).basis)) ≤ V.data.a (Z a)
  S : Fin r × Fin r → MvPolynomial (Fin m) ℤ
  flag : ∀ᶠ a in (L : Filter ℕ), frameValue S (x a) ∈
    arithmeticFrameClosure (orbitFrames V.label (pointGroup V.weight V.label (H a)) (H a))
  formula : ∀ᶠ a in (L : Filter ℕ), ∀ᶠ w in 𝓝 (z a),
    (∀ i ∈ N.s, MvPolynomial.eval w (N.p a i) = 0) →
      frameValue S w = ((F a).θ w)⁻¹ * (F a).S ((F a).π w)

variable {V} {L : Ultrafilter ℕ} {u : ℕ → ℕ} {g : ℝ} {Z : ℕ → Subvariety X}
    (e : V.AffineInput L u g Z) (hu : 0 ≤ g ∧ Tendsto u (L : Filter ℕ) atTop)
    (hm : M.StableOverAlgebraics)
include hu hm

theorem AffineInput.lands :
    ∀ᶠ a in (L : Filter ℕ), (e.F a).LandsOn e.N.s (e.N.p a) (e.B.Y a) := by
  have ht (i) : (fun a => e.x a (e.idx i)) =ᶠ[(L : Filter ℕ)] fun a => M.chart e.j (e.y a) i :=
    e.coords.mono fun _ h => (congrFun h i).symm
  exact FrameChart.eventually_landsOn e.idx e.B e.base hu hm
    (fun i => (e.sample.point (e.idx i)).congr (ht i)) e.gap
    (fun i => (e.close (e.idx i)).congr ((ht i).sub .rfl)) e.N e.F e.recovers

theorem AffineInput.precision :
    Nonempty (V.PrecisionInput L u g Z e.B.Y) := by
  classical
  have hh (a) : ∃ F : V.FrameChart (e.z a), F.LandsOn e.N.s (e.N.p a) (e.B.Y a) ∧
      ((e.F a).LandsOn e.N.s (e.N.p a) (e.B.Y a) → F = e.F a) := by
    by_cases ha : (e.F a).LandsOn e.N.s (e.N.p a) (e.B.Y a)
    · exact ⟨_,ha,fun _ => rfl⟩
    obtain ⟨F,hF⟩ := V.defaultFrame (e.z a) (e.B.Y a) e.N.s (e.N.p a)
    exact ⟨F,hF,fun h => (ha h).elim⟩
  choose F hF he using hh
  have ht := (e.lands hu hm).mono fun a ha => he a ha
  refine V.precisionInput_of_affine hu.2 e.dim e.sample e.close e.gap e.projection e.inverse e.left
    e.low e.horizontal e.N F hF ?_ ?_ e.polarized e.height e.rank e.S e.flag ?_
  · filter_upwards [ht,e.lifts] with a h h'
    rwa [h]
  · filter_upwards [ht,e.rows] with a h h'
    rwa [h]
  filter_upwards [ht,e.formula] with a h h'
  rwa [h]

end
end ZilberPink.Coordinates.Variation
