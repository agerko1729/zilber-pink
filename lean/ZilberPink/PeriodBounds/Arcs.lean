import ZilberPink.BKUFieldProjector
import ZilberPink.GradeLimit
import ZilberPink.Isolation.Excess
import ZilberPink.PeriodBounds.Moving
import ZilberPink.PeriodBounds.Periods
import ZilberPink.PeriodBounds.Witnesses

/-!
# Limiting relative rank along a family of Lie projectors
-/

namespace ZilberPink.Coordinates.HorizontalDimension

open Filter Set GradeProjection EndHodge
open scoped Topology Matrix.Norms.Elementwise
noncomputable section

variable {B : ModelObj} {r : ℕ} {V : Variation B.M r} {g : Vec 1 → B.X} {l : Filter (Vec 1)}

/-- No rationality, orthogonality or positivity is imposed on a moving witness. -/
def Witness (V : Variation B.M r) (x y : B.X) (P : Mat (r*r)) : Prop :=
  P * P = P ∧ grade V.weight V.label (V.H x y) ∈ fixedSpace P ∧ GradingLie.Closed (fixedSpace P)

/-- Polynomial dependence on a sample approaching the origin. The degree
can depend on the whole sample. -/
def DimAtMost {I : Type} {n : ℕ} (l : Filter I) (f : I → Vec n) (d : ℕ) : Prop :=
  ∃ (U : Set I) (_ : U ∈ l) (b : ℕ), ∀ J, d < J.card →
    IncidenceCount.Dependent (fun t : U => f t) b J

theorem limiting_rank (hg : B.M.Plot g) (hl : l ≤ 𝓝 0) (P : Vec 1 → Mat (r*r))
    (hp : Tendsto P l (𝓝 (V.gradingProjector (g 0)).val))
    (hi : ∀ᶠ t in l, Witness V (g 0) (g t) (P t)) (N : Submodule ℂ (Mat r))
    (hn : ∀ᶠ t in l, Normalizes N (grade V.weight V.label (V.H (g 0) (g t)))) :
    ∀ᶠ t in l, Filtered.rank (parabolicSpace V.label (V.H (g 0) (g t))) (fixedSpace (P t) ⊓ N) ≤
      Filtered.rank (parabolicSpace V.label (V.H (g 0) (g 0))) (V.pointLieSpace (g 0) ⊓ N) := by
  let H := fun t => V.H (g 0) (g t)
  let D := fun t => grade V.weight V.label (H t)
  have hc : ContinuousAt D 0 :=
    continuousAt_pi.mpr fun i => continuousAt_pi.mpr fun j =>
      (V.grade_analyticAt hg (V.covers (g 0)) i j).continuousAt
  have hu : ∀ᶠ t in l, (H t).det ≠ 0 :=
    ((hg.eventually_of_near (V.openPatch _ _ (V.covers (g 0)))).filter_mono hl).mono
      fun _ ht => (V.polarized _ _ ht).basis
  have hb : (H 0).det ≠ 0 := (V.polarized _ _ (V.covers _)).basis
  rw [← fixedSpace_eq (V.gradingProjector (g 0))]
  apply eventually_rank_fixed_le N hu hb (hc.tendsto.mono_left hl) hp
  filter_upwards [hi, hn] with t ht hN X hX
  exact ⟨ht.2.2 _ ht.2.1 _ hX.1, hN _ hX.2⟩

open SolutionGraph

theorem arc_upper (hg : B.M.Plot g) [l.NeBot] (hl : l ≤ 𝓝[≠] 0) (P : Vec 1 → Mat (r*r))
    (hp : Tendsto P l (𝓝 (V.gradingProjector (g 0)).val))
    (hi : ∀ᶠ t in l, Witness V (g 0) (g t) (P t)) {d : ℕ}
    (hdep : DimAtMost l (fun t => pack (P t)) d)
    (N : Submodule ℂ (Mat r))
    (hm : ∀ᶠ t in 𝓝 0, grade V.weight V.label (V.H (g 0) (g t)) -
      grade V.weight V.label (V.H (g 0) (g 0)) ∈ N ∧
      Normalizes N (grade V.weight V.label (V.H (g 0) (g t))))
    {k : Vec 1 → (space B r).X} (hk : (space B r).M.Plot k) (he : project ∘ k = g)
    (hf : FlagLift (V.pullback (regular B r)) matrix k) {Z : Subvariety (space B r).X}
    (hz : Locus (B := space B r) k Z)
    (hn : ∀ y ∈ (Z : Set (space B r).X), Normalized V.label (V.H (g 0) (g 0)) (matrix y)) :
    sdim Z ≤ sdim ((regular B r).imageClosure Z) + d +
      Filtered.rank (parabolicSpace V.label (V.H (g 0) (g 0))) (V.pointLieSpace (g 0) ⊓ N) := by
  let x := g 0
  let H := fun t => V.H x (g t)
  let p := Filtered.rank (parabolicSpace V.label (H 0)) (V.pointLieSpace x ⊓ N)
  have hpos : 0 ≤ p := Filtered.rank_nonneg _ _
  have hl' : l ≤ 𝓝 0 := hl.trans nhdsWithin_le_nhds
  have hr := limiting_rank hg hl' P hp hi N ((hm.mono fun _ ht => ht.2).filter_mono hl')
  have hu : ∀ᶠ t in 𝓝 0, (H t).det ≠ 0 :=
    (hg.eventually_of_near (V.openPatch _ _ (V.covers x))).mono fun _ ht => (V.polarized _ _ ht).basis
  have he' (t) : project (k t) = g t := congrFun he t
  have hf' : ∀ᶠ t in 𝓝 0, ∀ j, step V.label (matrix (k t)) j = step V.label (H t) j := by
    filter_upwards [hf] with t ht j
    have h : step V.label (matrix (k t)) j = step V.label (V.H (project (k 0)) (project (k t))) j := ht j
    rwa [he', he'] at h
  obtain ⟨U, hU, b, hb⟩ := hdep
  let S := {t ∈ U | k t ∈ (Z : Set _) ∧ (H t).det ≠ 0 ∧
    (∀ j, step V.label (matrix (k t)) j = step V.label (H t) j) ∧
    grade V.weight V.label (H t) - grade V.weight V.label (H 0) ∈ N ∧
    Witness V x (g t) (P t) ∧ Filtered.rank (parabolicSpace V.label (H t)) (fixedSpace (P t) ⊓ N) ≤ p}
  have hS : S ∈ l := by
    filter_upwards [hU, hz.lands.filter_mono hl', hu.filter_mono hl',
      hf'.filter_mono hl', hm.filter_mono hl', hi, hr] with t ht hz' hu' hf'' hm' hi' hr'
    exact ⟨ht, hz', hu', hf'', hm'.1, hi', hr'⟩
  have hds : closure (range (fun t : S => k t)) = (Z : Set _) := by
    rw [show range (fun t : S => k t) = k '' S from (range_comp k Subtype.val).trans (by rw [Subtype.range_val])]
    exact hz.closure_sample hk hl hS (image_subset_iff.mpr fun _ ht => ht.2.1)
  have hP : ∀ J, d < J.card → IncidenceCount.Dependent (fun t : S => pack (P t)) b J := by
    intro J hJ
    obtain ⟨q,hq,hdeg,hv,hz'⟩ := hb J hJ
    exact ⟨q,hq,hdeg,hv,fun t => hz' ⟨t.val,t.property.1⟩⟩
  have hw (t : S) : Witness V x (g t) (P t) := t.property.2.2.2.2.2.1
  have hh := flag_dimension_le (w := V.weight) (N := N) (p := p.toNat)
    hu.self_of_nhds hn (fun t : S => k t) hds (fun t : S => P t) (fun t : S => H t) hP
    (fun t => t.property.2.2.1) (fun t => t.property.2.2.2.1)
    (fun t => (hw t).1) (fun t => (hw t).2.1) (fun t => t.property.2.2.2.2.1)
    (fun t => by rw [Int.toNat_of_nonneg hpos]; exact t.property.2.2.2.2.2.2)
  change sdim Z ≤ sdim ((regular B r).imageClosure Z) + d + p
  omega

end
end ZilberPink.Coordinates.HorizontalDimension

/-!
## Projector families at isolated orbit losses

A family of grading witnesses along a nonconstant period arc through
a source-optimal point cannot be confined to an algebraic curve
if the witnesses converge to the full point Lie projector.
-/

namespace ZilberPink.Coordinates.HorizontalDimension

open Filter Set EndHodge
open scoped Topology Matrix.Norms.Elementwise
noncomputable section

variable {B : ModelObj} {r : ℕ} {V : Variation B.M r} {g : Vec 1 → B.X}
  {l : Filter (Vec 1)} [l.NeBot] {Y : Subvariety B.X}

/-- A nonconstant arc whose projectors lie in an algebraic family of
dimension at most d gains at most d − 1 in source defect from its
center to its Zariski closure. The limit is the full point Lie projector. -/
theorem defect_bound (hg : B.M.Plot g)
    (hn : ¬ ∀ᶠ t in 𝓝 0, g t = g 0) (hy : Locus g Y) (hl : l ≤ 𝓝[≠] 0)
    (P : Vec 1 → Mat (r*r)) (hp : Tendsto P l (𝓝 (V.gradingProjector (g 0)).val))
    (hi : ∀ᶠ t in l, Witness V (g 0) (g t) (P t)) {d : ℕ}
    (hdep : DimAtMost l (fun t => pack (P t)) d) :
    1 + V.data.a Y ≤ sdim Y + d + V.pointOrbitRank (g 0) := by
  obtain ⟨k, Z, hk, he, hf, _, hz, hπ, hN, hlow⟩ := period_arc V hg hn hy
  obtain ⟨Q⟩ := B.exists_smoothPiece Y
  obtain ⟨b, _⟩ := (whole Q.B.X).isIrreducible.1
  obtain ⟨N, hm, hr⟩ := arc_moving_loss V hg hy Q b
  have hu := arc_upper hg hl P hp hi hdep N hm hk he hf hz hN
  rw [hπ] at hu
  have hd := hlow Q b
  omega

/-- An optimal point admits no nonconstant arc carrying a one-dimensional
family of Lie witnesses converging to its full Lie projector. -/
theorem constant_at_optimal (hg : B.M.Plot g)
    (hy : ∀ᶠ t in 𝓝 0, g t ∈ (Y : Set B.X))
    (hx : point (g 0) ∈ optima V.data.e (inside (Y : Set B.X))) (hl : l ≤ 𝓝[≠] 0)
    (P : Vec 1 → Mat (r*r)) (hp : Tendsto P l (𝓝 (V.gradingProjector (g 0)).val))
    (hi : ∀ᶠ t in l, Witness V (g 0) (g t) (P t))
    (hdep : DimAtMost l (fun t => pack (P t)) 1) :
    ∀ᶠ t in 𝓝 0, g t = g 0 := by
  by_contra hn
  obtain ⟨W,hW⟩ := exists_locus hg
  have hlt : point (g 0) < W := by
    refine lt_of_le_of_ne (singleton_subset_iff.mpr hW.lands.self_of_nhds) ?_
    intro he
    subst W
    exact hn hW.lands
  have hu := defect_bound (V := V) hg hn hW hl P hp hi hdep
  have he := hx.2 W (hW.minimal _ Y.isClosed hy) hlt
  change V.data.a (point (g 0)) - sdim (point (g 0)) < V.data.a W - sdim W at he
  rw [V.domain_point, B.point_dim] at he
  omega

theorem DimAtMost.of_sdim {n d : ℕ} {Z : Subvariety (AffinePrincipal.obj (PeriodAffine.unit n) one_ne_zero).X}
    {I : Type} {f : I → Vec n} {L : Filter I} (hz : sdim Z ≤ d)
    (hf : ∀ᶠ t in L, PeriodAffine.into (f t) ∈ (Z : Set (AffinePrincipal.obj (PeriodAffine.unit n) one_ne_zero).X)) : DimAtMost L f d := by
  obtain ⟨b, hb⟩ := dependent_of_sdim hz
  let U := {t | PeriodAffine.into (f t) ∈ (Z : Set (AffinePrincipal.obj (PeriodAffine.unit n) one_ne_zero).X)}
  exact ⟨U, hf, b, hb (fun t : U => f t) (fun t => t.property)⟩

end
end ZilberPink.Coordinates.HorizontalDimension
