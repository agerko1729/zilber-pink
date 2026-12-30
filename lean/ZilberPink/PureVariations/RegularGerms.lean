import ZilberPink.AlgebraicLocalRatios
import ZilberPink.AlgebraicLocalSmooth
import ZilberPink.PGSmooth
import ZilberPink.SheafHodgeData

/-!
# Classical smooth complex quasi-projective varieties

Use the complex points, their Zariski topology and the rings of regular
function germs. Require the existence of a locally closed embedding in
projective space inducing these rings. No embedding is part of the data.
Smoothness is regularity of the local rings.
-/

namespace ZilberPink.Coordinates.PureVariations
open Set Filter Topology
open scoped Topology
noncomputable section

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {n m : ℕ}

/-- The filter within the whole space equals the ordinary neighborhood filter. -/
abbrev ScalarGerm (x : X) := Germ (𝓝[univ] x) ℂ

abbrev Stalks (X : Type) [TopologicalSpace X] := (x : X) → Subring (ScalarGerm x)

/-- Ratios of homogeneous coordinates on the chart where coordinate `j` is nonzero. -/
def affineCoordinates (v : X → Vec n) (j : Fin n) (x : X) : Vec n :=
  fun k => v x k / v x j

/-- On every chart through a point, the regular germs are precisely
the polynomial fractions whose denominators do not vanish there. -/
def HasStalks (O : Stalks X) (v : X → Vec n) : Prop :=
  ∀ (x : X) (j : Fin n), v x j ≠ 0 → ∀ a : ScalarGerm x,
    a ∈ O x ↔ ∃ p q : MvPolynomial (Fin n) ℂ,
      MvPolynomial.eval (affineCoordinates v j x) q ≠ 0 ∧
        a = Germ.ofFun (fun y => MvPolynomial.eval (affineCoordinates v j y) p /
          MvPolynomial.eval (affineCoordinates v j y) q)

/-- A classical smooth irreducible complex quasi-projective variety.
The ambient space is the projectivization of the complex coordinate space. -/
structure ClassicalBase where
  X : Type
  [top : TopologicalSpace X]
  [irr : IrreducibleSpace X]
  O : Stalks X
  quasiprojective : ∃ (n : ℕ) (f : X → Ambient.Space n),
    IsEmbedding f ∧ IsLocallyClosed (range f) ∧ HasStalks O (Ambient.rep ∘ f)
  smooth : ∀ x, IsRegularLocalRing (O x)

attribute [instance] ClassicalBase.top ClassicalBase.irr

namespace HasStalks

variable {O : Stalks X} {v u : X → Vec n}

theorem rescale (h : HasStalks O v) (he : ∀ x, ∃ c : ℂ, c ≠ 0 ∧ u x = c • v x) :
    HasStalks O u := by
  intro x j hj a
  have hi : v x j ≠ 0 := by
    obtain ⟨c, _, hc⟩ := he x
    rw [hc] at hj
    exact right_ne_zero_of_mul hj
  have hh : affineCoordinates u j = affineCoordinates v j := by
    funext y k
    obtain ⟨c, hc, he'⟩ := he y
    simp only [affineCoordinates, he', Pi.smul_apply, smul_eq_mul]
    exact mul_div_mul_left _ _ hc
  rw [hh]
  exact h x j hi a

variable [IrreducibleSpace X] {M : ProjectiveModel X n}

theorem range_eq (h : HasStalks O M.rep) {x : X} {j : Fin n} (hj : M.rep x j ≠ 0) :
    (M.localGerm (whole X) (mem_univ x) hj).range = O x := by
  ext a
  exact (M.mem_localGerm_range (whole X) (mem_univ x) hj a).trans (h x j hj a).symm

def stalkEquiv (h : HasStalks O M.rep) {x : X} {j : Fin n} (hj : M.rep x j ≠ 0) :
    M.localRing (whole X) (mem_univ x) hj ≃+* O x :=
  (M.localGermEquiv (whole X) (mem_univ x) hj).trans (RingEquiv.subringCongr (h.range_eq hj))

theorem smooth_iff (h : HasStalks O M.rep) :
    M.Smooth ↔ ∀ x, IsRegularLocalRing (O x) := by
  rw [M.smooth_iff_regularLocalRing]
  constructor
  · intro hs x
    obtain ⟨j, hj⟩ := Segre.exists_nonzero (M.nonzero x)
    letI := hs x j hj
    exact IsRegularLocalRing.of_ringEquiv (R := M.localRing (whole X) (mem_univ x) hj) (h.stalkEquiv hj)
  intro hs x j hj
  letI := hs x
  exact IsRegularLocalRing.of_ringEquiv (h.stalkEquiv hj).symm

end HasStalks

/-- Regular function germs in a projective presentation. The choice
of a chart in this definition does not affect the ring. -/
def coordinateStalks [IrreducibleSpace X] (M : ProjectiveModel X n) : Stalks X :=
  fun x => (M.localGerm (whole X) (mem_univ x) (Segre.exists_nonzero (M.nonzero x)).choose_spec).range

theorem has_coordinateStalks [IrreducibleSpace X] (M : ProjectiveModel X n) :
    HasStalks (coordinateStalks M) M.rep := by
  intro x j hj a
  rw [coordinateStalks, M.localGerm_range_eq (whole X) (mem_univ x) _ hj]
  exact M.mem_localGerm_range (whole X) (mem_univ x) hj a

namespace ClassicalBase

def ofModel (B : ModelObj) : ClassicalBase where
  X := B.X
  O := coordinateStalks B.M
  quasiprojective := ⟨B.n, B.intoAmbient, B.isEmbedding_intoAmbient,
    B.isLocallyClosed_range_intoAmbient, (has_coordinateStalks B.M).rescale B.intoAmbient_coordinates⟩
  smooth := (has_coordinateStalks B.M).smooth_iff.mp B.smooth

structure Presentation (S : ClassicalBase) where
  n : ℕ
  M : ProjectiveModel S.X n
  compatible : HasStalks S.O M.rep

def modelPresentation (B : ModelObj) : (ofModel B).Presentation :=
  ⟨B.n, B.M, has_coordinateStalks B.M⟩

def Presentation.obj {S : ClassicalBase} (P : S.Presentation) : ModelObj where
  X := S.X
  n := P.n
  M := P.M
  smooth := P.compatible.smooth_iff.mpr S.smooth

@[simp] theorem modelPresentation_obj (B : ModelObj) : (modelPresentation B).obj = B := rfl

theorem Presentation.stalks_eq {S : ClassicalBase} (P : S.Presentation) :
    coordinateStalks P.M = S.O :=
  funext fun x => P.compatible.range_eq (Segre.exists_nonzero (P.M.nonzero x)).choose_spec

@[simp] theorem ofModel_obj {S : ClassicalBase} (P : S.Presentation) : ofModel P.obj = S := by
  cases S
  unfold ofModel Presentation.obj
  congr 1
  exact P.stalks_eq

/-- A map is Zariski continuous and pulls regular scalar germs back
to regular germs. Continuity makes pullback independent of the
function representing the germ. -/
def Regular (S T : ClassicalBase) (f : S.X → T.X) : Prop :=
  Continuous f ∧ ∀ (x : S.X) (g : T.X → ℂ), Germ.ofFun g ∈ T.O (f x) →
    Germ.ofFun (g ∘ f) ∈ S.O x

theorem regular_id (S : ClassicalBase) : S.Regular S id :=
  ⟨continuous_id, fun _ _ h => h⟩

theorem Regular.comp {S T R : ClassicalBase} {f : S.X → T.X} {g : T.X → R.X}
    (hg : T.Regular R g) (hf : S.Regular T f) : S.Regular R (g ∘ f) :=
  ⟨hg.1.comp hf.1, fun x k h => hf.2 x _ (hg.2 (f x) k h)⟩

namespace Presentation

open MvPolynomial
variable {S T : ClassicalBase} (P : S.Presentation) (Q : T.Presentation)
  {x : S.X} {i : Fin P.n}

/-- A representative of a regular germ agrees locally with a
polynomial fraction in any chosen source chart through the point. -/
theorem mem_stalk_iff (hi : P.M.rep x i ≠ 0) (g : S.X → ℂ) :
    Germ.ofFun g ∈ S.O x ↔ ∃ p q : MvPolynomial (Fin P.n) ℂ, ∀ᶠ y in 𝓝 x,
      eval (P.M.chart i y) q ≠ 0 ∧
        g y = eval (P.M.chart i y) p / eval (P.M.chart i y) q := by
  rw [P.compatible x i hi]
  constructor
  · rintro ⟨p, q, hq, h⟩
    have he := Germ.coe_eq.mp h
    rw [nhdsWithin_univ] at he
    have hn := (P.M.isClosed_chart_equation i q).isOpen_compl.mem_nhds (x := x)
      (fun h => hq (h hi))
    refine ⟨p, q, ?_⟩
    filter_upwards [hn, he] with y hy he'
    exact ⟨fun hz => hy fun _ => hz, he'⟩
  rintro ⟨p, q, h⟩
  refine ⟨p, q, h.self_of_nhds.1, Germ.coe_eq.mpr ?_⟩
  exact mem_nhdsWithin_of_mem_nhds (h.mono fun _ h => h.2)

theorem coordinate_mem (hi : P.M.rep x i ≠ 0) (k : Fin P.n) :
    Germ.ofFun (fun y => P.M.chart i y k) ∈ S.O x := by
  apply (P.mem_stalk_iff hi _).mpr
  exact ⟨MvPolynomial.X k, 1, .of_forall fun y => by simp⟩

end Presentation
end ClassicalBase
end
end ZilberPink.Coordinates.PureVariations

/-!
## Classical neighborhoods and holomorphic plots

On any projective presentation, scalar germs recover the complex
topology and the analytic plots used for the filtration.
-/

namespace ZilberPink.Coordinates.PureVariations.ClassicalBase
open Set Filter
open scoped Topology
noncomputable section
variable (S : ClassicalBase)

/-- Classical neighborhoods are generated by Zariski neighborhoods
and the preimages of complex neighborhoods under regular functions. -/
def neighborhood (x : S.X) : Filter S.X :=
  𝓝 x ⊓ ⨅ (g : S.X → ℂ) (_ : Germ.ofFun g ∈ S.O x), comap g (𝓝 (g x))

theorem le_neighborhood_iff (x : S.X) (F : Filter S.X) :
    F ≤ S.neighborhood x ↔ F ≤ 𝓝 x ∧
      ∀ (g : S.X → ℂ), Germ.ofFun g ∈ S.O x → Tendsto g F (𝓝 (g x)) := by
  simp only [neighborhood, le_inf_iff, le_iInf_iff, ← map_le_iff_le_comap, Tendsto]

/-- Complex points with the classical topology. -/
def Points := S.X

def point (x : S.X) : S.Points := x
def value (x : S.Points) : S.X := x

instance pointsTopology : TopologicalSpace S.Points where
  IsOpen U := ∀ x, S.point x ∈ U → S.point ⁻¹' U ∈ S.neighborhood x
  isOpen_univ := fun _ _ => univ_mem
  isOpen_inter _ _ hu hv := fun x hx => inter_mem (hu x hx.1) (hv x hx.2)
  isOpen_sUnion _ hU := fun x ⟨u, hu, hx⟩ =>
    mem_of_superset (hU u hu x hx) (fun _ h => ⟨u, hu, h⟩)

abbrev analyticBase := TopCat.of S.Points

/-- A holomorphic germ into the variety, centered at the origin
of a complex coordinate space. The continuity here is Zariski
continuity at the origin from the ordinary complex topology. -/
def Plot {d : ℕ} (p : Vec d → S.X) : Prop :=
  ContinuousAt p 0 ∧ ∀ g : S.X → ℂ, Germ.ofFun g ∈ S.O (p 0) → AnalyticAt ℂ (g ∘ p) 0

/-- Holomorphic maps preserve germs of holomorphic plots. -/
def Holomorphic (T : ClassicalBase) (f : S.X → T.X) : Prop :=
  ∀ {d : ℕ} {p : Vec d → S.X}, S.Plot p → T.Plot (f ∘ p)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Holomorphy at a point tested by the holomorphic germs through it. -/
def HolomorphicAt (f : S.X → E) (x : S.X) : Prop :=
  ∀ (d : ℕ) (p : Vec d → S.X), S.Plot p → p 0 = x → AnalyticAt ℂ (f ∘ p) 0

namespace Presentation
variable {S} (P : S.Presentation) {x : S.X}

theorem germAnalytic_of_regular {g : S.X → ℂ} (hg : Germ.ofFun g ∈ S.O x) :
    P.M.GermAnalytic g x := by
  obtain ⟨i, hi⟩ := Segre.exists_nonzero (P.M.nonzero x)
  obtain ⟨p, q, h⟩ := (P.mem_stalk_iff hi g).mp hg
  have ha (c : MvPolynomial (Fin P.n) ℂ) :
      AnalyticAt ℂ (fun v => MvPolynomial.eval v c) (P.M.chart i x) :=
    AnalyticAt.aeval_mvPolynomial (analyticAt_pi_iff.mp analyticAt_id) c
  obtain ⟨U, hU, ho, hx⟩ := mem_nhds_iff.mp h
  exact ⟨i, hi, _, (ha p).div (ha q) h.self_of_nhds.1,
    (P.M.near_of_isOpen ho hx).mono fun _ hy => (hU hy).2⟩

/-- The intrinsic filter is the neighborhood filter in every
projective presentation, transferred to the original carrier. -/
theorem near_iff (x : S.X) (A : S.X → Prop) :
    P.M.Near x A ↔ ∀ᶠ y in S.neighborhood x, A y := by
  constructor
  · rintro ⟨j, hj, U, hU, h⟩
    obtain ⟨hz, hg⟩ := (S.le_neighborhood_iff x _).mp le_rfl
    have ht : Tendsto (P.M.chart j) (S.neighborhood x) (𝓝 (P.M.chart j x)) :=
      tendsto_pi_nhds.mpr fun k => hg _ (P.coordinate_mem hj k)
    filter_upwards [hz ((P.M.isOpen_chartDomain j).mem_nhds hj), ht.eventually hU] with y hy hy'
    exact h y hy hy'
  intro h
  have ht : Tendsto P.M.value (𝓝 (P.M.point x)) (S.neighborhood x) := by
    apply (S.le_neighborhood_iff x _).mpr
    refine ⟨P.M.continuous_value.tendsto _, fun g hg => ?_⟩
    exact (P.germAnalytic_of_regular hg).continuousAt
  exact (P.M.eventually_point_iff _ _).mp (ht.eventually h)

/-- The homeomorphism is the identity on points. -/
def points : S.Points ≃ₜ P.M.Points where
  toEquiv := Equiv.refl S.X
  continuous_toFun := continuous_def.mpr fun U h x hx =>
    (P.near_iff x _).mp ((P.M.isOpen_points_iff U).mp h x hx)
  continuous_invFun := continuous_def.mpr fun _ h =>
    (P.M.isOpen_points_iff _).mpr fun x hx => (P.near_iff x _).mpr (h x hx)

theorem pointsTopology_eq : S.pointsTopology = P.M.pointsTopology := by
  ext U
  exact ⟨fun h x hx => (P.near_iff x _).mpr (h x hx),
    fun h x hx => (P.near_iff x _).mp (h x hx)⟩

/-- The topological spaces on which the local systems live agree,
including their underlying points. -/
theorem analyticBase_eq : S.analyticBase = P.M.analyticBase :=
  congrArg (fun t : TopologicalSpace S.X => @TopCat.of S.X t) P.pointsTopology_eq

theorem plot_iff {d : ℕ} (p : Vec d → S.X) : S.Plot p ↔ P.M.Plot p := by
  constructor
  · rintro ⟨hc, h⟩
    obtain ⟨j, hj⟩ := Segre.exists_nonzero (P.M.nonzero (p 0))
    exact ⟨j, hc ((P.M.isOpen_chartDomain j).mem_nhds hj),
      analyticAt_pi_iff.mpr fun k => h _ (P.coordinate_mem hj k)⟩
  intro hp
  exact ⟨P.M.continuous_value.continuousAt.comp hp.continuousAt_point,
    fun g hg => (P.germAnalytic_of_regular hg).plot hp⟩

end Presentation

end
end ZilberPink.Coordinates.PureVariations.ClassicalBase
