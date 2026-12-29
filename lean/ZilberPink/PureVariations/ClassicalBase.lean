import ZilberPink.AlgebraicLocalRatios
import ZilberPink.AlgebraicLocalSmooth
import ZilberPink.SheafComparison.Base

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

theorem exists_presentation (S : ClassicalBase) : Nonempty S.Presentation := by
  obtain ⟨n, f, he, hl, h⟩ := S.quasiprojective
  exact ⟨⟨n, (Ambient.model n).onEmbedding he hl, h⟩⟩

def presentation (S : ClassicalBase) : S.Presentation := Classical.choice S.exists_presentation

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

/-- Intrinsic regularity is equivalent to chart regularity for any
compatible pair of projective presentations. -/
theorem regular_iff (f : S.X → T.X) :
    S.Regular T f ↔ P.M.RegularInCharts Q.M f := by
  constructor
  · rintro ⟨hc, h⟩ x
    obtain ⟨i, hi⟩ := Segre.exists_nonzero (P.M.nonzero x)
    obtain ⟨j, hj⟩ := Segre.exists_nonzero (Q.M.nonzero (f x))
    have hk (k : Fin Q.n) := (P.mem_stalk_iff hi _).mp (h x _ (Q.coordinate_mem hj k))
    choose p q hpq using hk
    have h₁ : ∀ᶠ y in 𝓝 x, P.M.rep y i ≠ 0 := (P.M.isOpen_chartDomain i).mem_nhds hi
    have h₂ : ∀ᶠ y in 𝓝 x, Q.M.rep (f y) j ≠ 0 :=
      ((Q.M.isOpen_chartDomain j).preimage hc).mem_nhds hj
    have he := h₁.and (h₂.and (eventually_all.mpr hpq))
    obtain ⟨U, hU, ho, hx⟩ := mem_nhds_iff.mp he
    exact ⟨U, i, j, p, q, ho, hx, hU⟩
  intro hf
  refine ⟨hf.continuous, fun x g hg => ?_⟩
  obtain ⟨U, i, j, p, q, ho, hx, h⟩ := hf x
  obtain ⟨a, b, hab⟩ := (Q.mem_stalk_iff (h x hx).2.1 g).mp hg
  have hratio (c : MvPolynomial (Fin Q.n) ℂ) :=
    ProjectiveModel.ratio_of_polynomial U (P.M.chart i) (Q.M.chart j ∘ f)
      (fun k => ⟨p k, q k, fun y hy => (h y hy).2.2 k⟩) c
  obtain ⟨A, C, hA⟩ := hratio a
  obtain ⟨B, D, hB⟩ := hratio b
  apply (P.mem_stalk_iff (h x hx).1 _).mpr
  refine ⟨A * D, C * B, ?_⟩
  filter_upwards [ho.mem_nhds hx, (hf.continuous.tendsto x).eventually hab] with y hy he
  obtain ⟨hC, ha⟩ := hA y hy
  obtain ⟨hD, hb⟩ := hB y hy
  simp only [Function.comp_apply] at ha hb ⊢
  have hn : eval (P.M.chart i y) B ≠ 0 := by
    intro hz
    exact he.1 (by rw [hb, hz, zero_div])
  rw [map_mul, map_mul, he.2, ha, hb]
  exact ⟨mul_ne_zero hC hn, by field_simp⟩

/-- Two presentations of the same variety are regularly isomorphic
by the identity on the complex points. -/
def iso (P' : S.Presentation) : ModelObj.RegularIso P.obj P'.obj where
  map := Equiv.refl S.X
  regular := (P.regular_iff P' id).mp S.regular_id
  inverse := (P'.regular_iff P id).mp S.regular_id

variable (P' : S.Presentation)

theorem iso_var (Y : Subvariety S.X) : (P.iso P').var Y = Y := by
  apply SetLike.coe_injective
  exact ((P.iso P').var_image Y).trans (image_id _)

variable {r : ℕ} (V : Variation P'.obj.M r) {z : S.X}
    {Γ : Subgroup (RationalChange r)} (hg : V.monodromyGroup z ≤ Γ)
local notation "W" => Variation.pullback V (ModelObj.RegularIso.regular (iso P P'))
local notation "hg'" => le_trans (Variation.pullback_monodromyGroup_le V
  (ModelObj.RegularIso.regular (iso P P')) z) hg

theorem proper_iff :
    IsProperMap ((W).hodgePeriodMap hg' P.obj.smooth) ↔
      IsProperMap (V.hodgePeriodMap hg P'.obj.smooth) :=
  (P.iso P').proper_iff V hg

/-- The two atypicality tests define the same family at any common
level containing monodromy, without requiring properness. -/
theorem atypical_eq : BKU.atypical (W) hg' = BKU.atypical V hg := by
  ext Y
  rw [(P.iso P').atypical_iff V hg Y, P.iso_var P' Y]
  rfl

end Presentation
end ClassicalBase
end
end ZilberPink.Coordinates.PureVariations
