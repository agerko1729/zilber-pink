import ZilberPink.SpinProductRepresented
import ZilberPink.BKUReturnSweepStep
import ZilberPink.FilteredLie.Curves
import ZilberPink.TernaryHeight.Envelopes

/-!
# Arithmetic special subvarieties

For individually rational ternary monodromy ideals, the moving
adjoint has arithmetic specials on every smooth base stable over
the algebraic numbers. To transfer descent to the original system
we assume that monodromy accounts for the ambient orbit rank.
-/

/-! A simple ideal in a semisimple subalgebra of a product of
three-dimensional ideals projects isomorphically to at least
one factor. Its complement is the kernel of that projection. -/

namespace ZilberPink.Fuchsian.SpinSquare.Dimension

open Module Coordinates
open private three_le_rank from ZilberPink.FilteredLie.Gluing
open private matrix_conjugate from ZilberPink.SpinDimensionConjugate
noncomputable section

variable {A B : ModelObj} {r : ℕ} {V : Variation A.M r} {W : Variation B.M r}
  {x : A.X} {y : B.X} {D : V.MonodromySplit A.smooth x} {E : W.MonodromySplit B.smooth y}

private theorem exists_detecting_ideal (D : V.MonodromySplit A.smooth x) (u : D.movingLie ℂ) (hu : u ≠ 0) :
    ∃ J : LieIdeal ℂ (D.movingLie ℂ), IsAtom J ∧ u ∉ J.killingCompl := by
  obtain ⟨m, J, hJ, he, _⟩ := FrickeIdeal.ideal_decomposition D
  by_contra! h
  let f := ((killingForm ℂ (D.movingLie ℂ)).flip u).comp (D.movingLieEquiv ℂ).toLinearMap
  have ht : ⊤ ≤ f.ker := by
    rw [←he]
    exact iSup_le fun i v hv => (J i).mem_killingCompl.mp (h _ (hJ i)) _ hv
  letI := D.isKilling_movingLie ℂ
  apply hu
  apply (LieAlgebra.IsKilling.killingForm_nondegenerate ℂ (D.movingLie ℂ)).2
  intro v
  obtain ⟨w, rfl⟩ := (D.movingLieEquiv ℂ).surjective v
  exact ht (Submodule.mem_top : w ∈ ⊤)

theorem TernaryIdeals.of_le (h : TernaryIdeals D) (hle : E.movingLie ℂ ≤ D.movingLie ℂ) :
    TernaryIdeals E := by
  letI := D.isKilling_movingLie ℂ
  letI := E.isSemisimple_movingLie ℂ
  let g := LieSubalgebra.inclusion hle
  intro I hI
  letI := LieAlgebra.IsSemisimple.isSimple_of_isAtom I hI
  letI : Nontrivial I := (LieSubmodule.nontrivial_iff_ne_bot ℂ _ _).mpr hI.ne_bot
  obtain ⟨a, ha⟩ := exists_ne (0 : I)
  obtain ⟨J, hJ, hv⟩ := exists_detecting_ideal D (g a.val) (fun he => ha (Subtype.ext (Subtype.ext (congrArg (fun v : D.movingLie ℂ => v.val) he))))
  let K := J.killingCompl.comap g
  have hd : Disjoint I K := hI.not_le_iff_disjoint.mp fun ht => hv (ht a.property)
  have hi : I.toSubmodule ≤ K.killingCompl.toSubmodule :=
    fun _ hx => K.mem_killingCompl.mpr fun _ hy => FrickeIdeal.killing_disjoint hd.symm hy hx
  have hJ' := (h J hJ).1
  rw [Variation.MonodromySplit.idealCoordinates, Submodule.comap_equiv_eq_map_symm,
    (D.movingLieEquiv ℂ).symm.finrank_map_eq] at hJ'
  have hk : finrank ℂ K.killingCompl.toSubmodule ≤ 3 := by
    let q := J.killingCompl.toSubmodule.mkQ.comp g.toLinearMap
    have he : q.ker = K.toSubmodule := by
      unfold q
      rw [LinearMap.ker_comp, Submodule.ker_mkQ]
      rfl
    have hp := Submodule.finrank_add_eq_of_isCompl (LieSubmodule.isCompl_toSubmodule.mpr J.isCompl_killingCompl)
    have hq := Submodule.finrank_add_eq_of_isCompl (LieSubmodule.isCompl_toSubmodule.mpr K.isCompl_killingCompl)
    have ht := q.finrank_range_add_finrank_ker
    rw [he] at ht
    have hu := q.range.finrank_le
    have hw := J.killingCompl.toSubmodule.finrank_quotient_add_finrank
    omega
  have hl : 3 ≤ finrank ℂ I.toSubmodule := three_le_rank I
  constructor
  · rw [Variation.MonodromySplit.idealCoordinates, Submodule.comap_equiv_eq_map_symm,
      (E.movingLieEquiv ℂ).symm.finrank_map_eq]
    exact le_antisymm ((Submodule.finrank_mono hi).trans hk) hl
  have heq : I = K.killingCompl := by
    rw [← LieSubmodule.toSubmodule_inj]
    exact Submodule.eq_of_le_of_finrank_le hi (hk.trans hl)
  rw [heq]
  apply compl_defined E K
  intro σ v hv
  obtain ⟨w, hw⟩ := (D.movingLieEquiv ℂ).surjective (g (E.movingLieEquiv ℂ v))
  have he : D.movingLieEquiv ℂ (σ ∘ w) = g (E.movingLieEquiv ℂ (σ ∘ v)) := by
    apply Subtype.ext
    change D.E.asMatrix ℂ (σ ∘ w) = E.E.asMatrix ℂ (σ ∘ v)
    rw [matrix_conjugate, matrix_conjugate, show D.E.asMatrix ℂ w = E.E.asMatrix ℂ v from congrArg Subtype.val hw]
  change g (E.movingLieEquiv ℂ v) ∈ J.killingCompl at hv
  change g (E.movingLieEquiv ℂ (σ ∘ v)) ∈ J.killingCompl
  rw [←he]
  rw [←hw] at hv
  exact compl_defined D J (h J hJ).2 σ w hv

/-- Neither dominance nor finite index on monodromy is required. -/
theorem TernaryIdeals.pullback (h : TernaryIdeals D) {f : B.X → A.X}
    (hf : B.M.RegularInCharts A.M f) (E : (V.pullback hf).MonodromySplit B.smooth y) :
    TernaryIdeals E := by
  obtain ⟨F⟩ := V.exists_monodromySplit_smooth A.smooth (f y)
  apply (h.change_mark F).of_le
  rw [E.movingLie_complex, F.movingLie_complex]
  exact lieSpace_mono ((V.pullback hf).rational_algebraicMonodromy y) (V.rational_algebraicMonodromy (f y))
    (matrixClosure_le _ (V.rational_algebraicMonodromy (f y))
      (fun e he => mem_matrixClosure _ (V.pullback_monodromyGroup_le hf y he)))

end
end ZilberPink.Fuchsian.SpinSquare.Dimension

/-! An arithmetic sweep with no hypothesis on the fixed part. -/

namespace ZilberPink.Coordinates
open WeightedVariation
noncomputable section

namespace SpinProduct.HasTernaryIdeals

variable {A B : ModelObj} {r s : ℕ} {V : Variation A.M r} {W : Variation B.M s}

theorem pullback (h : HasTernaryIdeals (B := A) V) {f : B.X → A.X} (hf : B.M.RegularInCharts A.M f) :
    HasTernaryIdeals (B := B) (V.pullback hf) := by
  obtain ⟨x, D, hD⟩ := h
  let y := Classical.arbitrary B.X
  obtain ⟨E⟩ := (V.pullback hf).exists_monodromySplit_smooth B.smooth y
  exact ⟨y, E, hD.pullback hf E⟩

theorem external (hv : HasTernaryIdeals (B := A) V) (hw : HasTernaryIdeals (B := B) W)
    (he : W.weight = V.weight) : HasTernaryIdeals (B := A.product B) (V.productSum W he) := by
  obtain ⟨x, D, hD⟩ := hv
  obtain ⟨y, E, hE⟩ := hw
  let z : (A.product B).X := ⟨x, y⟩
  obtain ⟨G⟩ := (V.productSum W he).exists_monodromySplit_smooth (A.product B).smooth z
  exact ⟨z, G, external_ternary hD hE G⟩

theorem plus {w : ℤ} {U T : WeightedVariation A.M w}
    (hu : HasTernaryIdeals (B := A) U.V) (ht : HasTernaryIdeals (B := A) T.V) :
    HasTernaryIdeals (B := A) (U.plus T).V :=
  (ht.external hu (U.weight.trans T.weight.symm)).pullback (B := A) (A.M.regular_id.segreMk A.M.regular_id)

end SpinProduct.HasTernaryIdeals

namespace RankOneProducts
open SpinProduct Legendre Legendre.Factors AffinePrincipal Module
open private SmallMaps.ternary small_single from ZilberPink.FilteredLie.Gluing

private theorem elliptic_ternary : HasTernaryIdeals (B := line) ellipticEnd.V := by
  let V := standard.V
  let U := V.endomorphisms
  obtain ⟨x, _, hx⟩ := (U.group_isGreatest (whole line.X)).1
  obtain ⟨D⟩ := U.exists_monodromySplit_smooth line.smooth x
  refine ⟨x, D, SmallMaps.ternary (S := line) (small_single ?_) D⟩
  have hi : lieSpace (U.rational_algebraicMonodromy x) ≤ U.pointLieSpace x := by
    intro M hM
    have ht : M ∈ lie (U.genericGroup x) := U.lie_algebraicMonodromy_le line.smooth x hM
    rw [U.genericGroup_eq_of_max line.smooth hx] at ht
    exact ht
  have he := EndHodge.map_lieSpace V.weight V.label (V.polarized x x (V.covers x)).basis
  change (V.pointLieSpace x).map _ = U.pointLieSpace x at he
  rw [←he] at hi
  have hh := ((Submodule.finrank_mono hi).trans (Submodule.finrank_map_le _ _)).trans
    (V.pointLieSpace x).finrank_le
  change U.monodromyDimension x ≤ finrank ℂ (Mat 2) at hh
  exact hh.trans (by simp [Mat, finrank_matrix])

/-- The family includes arbitrary period-zero factors. -/
def ternaryFamily : SweepFamily where
  accepts {A} _ W := HasTernaryIdeals (B := A) W.V
  pull _ _ _ hf _ _ h := h.pullback hf
  prepend _ _ hf _ _ h := (elliptic_ternary.pullback hf).plus h

end RankOneProducts
end
end ZilberPink.Coordinates

/-!
## Hodge rank at arithmetically generic points

Only a dense open is needed here. All points of full arithmetic
closure lie on it, and their projections also have full closure.
-/

namespace ZilberPink.Coordinates

open Set Fuchsian.SpinSquare.Dimension
noncomputable section
variable {A : ModelObj} {ha : A.M.StableOverAlgebraics} {d r : ℕ} {x : A.X}

namespace ProjectiveModel.CoverProjection
variable {F : A.M.CoverProjection d} (hF : F.Arithmetic ha)

include hF in
theorem Arithmetic.generic_project (hx : A.M.arithmeticClosure {x} = univ) :
    ∃ u : F.sourceModel.X, u.val = x ∧ F.targetModel.M.arithmeticClosure {F.project u} = univ := by
  have mem (U : Set A.X) (ho : IsOpen U) (hn : U.Nonempty)
      (hi : ∀ σ, MapsTo (ha.act σ) U U) : x ∈ U := by
    by_contra he
    have hh := A.M.arithmeticClosure_minimal (ha.defined_of_mapsTo ho.isClosed_compl
      (ha.mapsTo_compl hi)) (singleton_subset_iff.mpr he)
    rw [hx] at hh
    obtain ⟨y, hy⟩ := hn
    exact hh (mem_univ y) hy
  let u : F.sourceModel.X := ⟨x, mem F.U F.openU F.nonempty hF.2.2⟩
  refine ⟨u, rfl, ?_⟩
  let S := F.targetModel.M.arithmeticClosure {F.project u}
  have hB : F.targetModel.M.StableOverAlgebraics := AffinePrincipal.stable F.p hF.1 F.ne_zero
  have hi : ∀ σ, MapsTo (hB.act σ) S S :=
    fun σ => mapsTo_iff_image_subset.mpr (hB.image_arithmeticClosure _ σ).subset
  by_contra hn
  have ht : Sᶜ.Nonempty := nonempty_compl.mpr hn
  let T := (Subtype.val : F.sourceModel.X → A.X) '' (F.project ⁻¹' Sᶜ)
  have ho : IsOpen T := F.openU.isOpenMap_subtype_val _
    ((F.targetModel.M.arithmeticClosure_closed _).isOpen_compl.preimage F.project_regular.continuous)
  have hne : T.Nonempty := (ht.preimage F.project_surjective).image _
  have he : ∀ σ, MapsTo (ha.act σ) T T := by
    rintro σ _ ⟨v, hv, rfl⟩
    refine ⟨hF.source_stable.act σ v, ?_, hF.source_act σ v⟩
    change F.project _ ∉ S
    rw [hF.project_act hB]
    exact hB.mapsTo_compl hi σ hv
  obtain ⟨v, hv, hxv⟩ := mem T ho hne he
  have h : v = u := Subtype.ext hxv
  subst v
  exact hv (F.targetModel.M.subset_arithmeticClosure _ (mem_singleton _))

end ProjectiveModel.CoverProjection

variable {V : Variation A.M r} {z : A.X} {D : V.MonodromySplit A.smooth z}

theorem ternary_generic_point (ha : A.M.StableOverAlgebraics)
    (h : TernaryIdeals (A := A) D) (hm : V.OrbitFromMonodromy)
    (hx : A.M.arithmeticClosure {x} = univ) : V.dimPointLie x = V.data.g (whole A.X) := by
  obtain ⟨d, F, hF⟩ := ha.exists_coverProjection
  obtain ⟨u, hu, hg⟩ := hF.generic_project hx
  obtain ⟨s, W, y, E, he, hh⟩ := F.ternary_loss h hm
  let B := F.targetModel
  have hb : B.M.StableOverAlgebraics := AffinePrincipal.stable F.p hF.1 F.ne_zero
  have hs : E.moving.variation.ArithmeticSpecials (B := B) := he.moving_specials hF.1
  letI := B.M.t1
  have hr := hs.domain_envelope hb (point (F.project u))
  have hi : hb.envelope (point (F.project u)) = whole B.X := SetLike.coe_injective hg
  rw [hi, Variation.domain_point] at hr
  have hl := hh u
  rw [hu, hr, sub_self] at hl
  letI := A.M.t1
  have heq : V.data.a (point x) = V.data.a (whole A.X) := by
    refine le_antisymm (V.domain_mono (le_whole _)) ?_
    rw [Variation.domain_point]
    exact sub_nonpos.mp hl
  obtain ⟨y, rfl, hy⟩ := (V.group_isGreatest (point x)).1
  exact hy.trans ((V.domain_eq_iff_group_eq_smooth A.smooth (le_whole _)).mp heq)

end
end ZilberPink.Coordinates

/-!
## Arithmetic descent across the complement of a dense open

Suppose every drop in point group dimension lies in some proper
arithmetic closed set. These sets need not be special or of bounded
degree. If local scalar incidences detect the orbit ranks, every
special subvariety descends. The projection in the proof is local
at the given point. It need not be étale on any other sheet.
-/

namespace ZilberPink.Coordinates.ScalarIncidence
open Function Set Filter Specialization
open scoped Topology
noncomputable section

variable {B : ModelObj} {d r : ℕ} {x : B.X}
local notation "K" => algebraicClosure ℚ ℂ
private abbrev Pol (k : ℕ) := MvPolynomial (Fin k) K

/-- Allow the arithmetic equation to vary with the zero of the germ. -/
private theorem persists_of_coverage {u : Vec d} {f : Vec d → ℂ}
    (hf : AnalyticAt ℂ f u) (hu : f u = 0)
    (h : ∀ᶠ v in 𝓝 u, f v = 0 → ∃ p : Pol d, p ≠ 0 ∧ value v p = 0) :
    ∀ᶠ v in 𝓝 u, Specialization.Specializes u v → f v = 0 := by
  classical
  letI : Countable (Pol d) := GaugeDescent.countable_equations
  let q := fun (p : {p : Pol d // p ≠ 0}) (_ : Unit) (v : Vec d) => value v p.val
  have hq (p) (i) (v) : AnalyticAt ℂ (q p i) v := by
    simp only [q, value, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_eq_eval_map]
    simpa only [MvPolynomial.aeval_eq_eval] using
      AnalyticAt.aeval_mvPolynomial (analyticAt_pi_iff.mp (analyticAt_id (z := v)))
        (MvPolynomial.map (algebraMap K ℂ) p.val)
  obtain ⟨F, hF⟩ := finite_cover hf q hq (h.mono fun v hv hz => by
    obtain ⟨p, hp, he⟩ := hv hz
    exact ⟨⟨p, hp⟩, fun _ => he⟩)
  let P := ∏ p ∈ F, p.val
  have hn : P ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p _ => p.property
  have hp : ∃ v, value v P ≠ 0 := by
    by_contra! hh
    apply hn
    apply MvPolynomial.map_injective _ (algebraMap K ℂ).injective
    rw [map_zero]
    exact MvPolynomial.funext fun v => by rw [MvPolynomial.eval_map, map_zero]; exact hh v
  refine persists_of_polynomial hf hu hp (hF.mono fun v hv hz => ?_)
  obtain ⟨p, hp, he⟩ := hv hz
  rw [show P = ∏ p ∈ F, p.val from rfl, map_prod]
  exact Finset.prod_eq_zero hp (he ())

private theorem projection_equation_at (hB : B.M.StableOverAlgebraics) {j : Fin B.n}
    (hj : B.M.rep x j ≠ 0) (hx : B.M.arithmeticClosure {x} ≠ univ)
    (hd : sdim (whole B.X) = (d : ℤ)) (π : Fin d → Fin B.n) :
    ∃ p : Pol d, p ≠ 0 ∧ value (B.M.chart j x ∘ π) p = 0 := by
  let Z := hB.envelope (point x)
  have hZ : Z ≠ whole B.X := fun he => hx (congrArg (fun Y : Subvariety B.X => (Y : Set B.X)) he)
  have hl := sdim_strictMono B.smooth.1 (lt_of_le_of_ne (le_whole Z) hZ)
  have hz : x ∈ (Z : Set B.X) := hB.le_envelope (point x) (mem_singleton x)
  cases d with
  | zero =>
    have ha : 0 ≤ sdim Z := Int.natCast_nonneg _
    omega
  | succ d =>
    obtain ⟨p, hp, he⟩ := hB.projection_equation (hB.envelope_defined (point x)) hz hj
      (show sdim Z ≤ (d : ℤ) by omega) π
    exact ⟨p, hp, he x hz hj⟩

/-- A scalar analytic zero persists along the arithmetic closure of
its center if every nearby zero lies in a proper arithmetic subset. -/
theorem persists_on_model (hB : B.M.StableOverAlgebraics) {f : B.X → ℂ}
    (hf : B.M.GermAnalytic f x) (hx : f x = 0)
    (h : B.M.Near x (fun y => f y = 0 → B.M.arithmeticClosure {y} ≠ univ)) :
    B.M.Near x (fun y => y ∈ B.M.arithmeticClosure {x} → f y = 0) := by
  obtain ⟨j, hj, π, s, hs, hpr, hrec⟩ := B.smooth.2 x
  let u := B.M.chart j x ∘ π
  have he : s u = B.M.chart j x := hrec.self.2
  have hf' : B.M.GermAnalytic (fun y (_ : Fin 1) => f y) x :=
    hf.comp (analyticAt_pi_iff.mpr fun _ => analyticAt_id)
  obtain ⟨g, hg, hG⟩ := hf'.in_chart hj
  let F := fun v => g (s v) 0
  have ha : AnalyticAt ℂ F u := (analyticAt_pi_iff.mp hg 0).comp_of_eq hs he
  have hu : F u = 0 := by
    unfold F
    rw [he, ←hG.self]
    exact hx
  obtain ⟨U, hU, hU'⟩ := (hG.and h).in_chart hj
  have ht : Tendsto s (𝓝 u) (𝓝 (B.M.chart j x)) := he ▸ hs.continuousAt.tendsto
  have hp := persists_of_coverage ha hu (by
    filter_upwards [hpr, ht.eventually hU] with v hv hw hz
    obtain ⟨hp, y, hy, he'⟩ := hv
    obtain ⟨hg, hh⟩ := hU' y hy (he'.symm ▸ hw)
    have hy' : f y = 0 := (congrFun hg 0).trans (he'.symm ▸ hz)
    have eq : B.M.chart j y ∘ π = v := he'.symm ▸ hp
    exact eq ▸ projection_equation_at hB hy (hh hy') rfl π)
  have hw : B.M.Near x (fun y => Specialization.Specializes u (B.M.chart j y ∘ π) →
      F (B.M.chart j y ∘ π) = 0) :=
    ⟨j, hj, _, (Segre.analyticAt_restrict π _).continuousAt.tendsto.eventually hp, fun _ _ hv => hv⟩
  refine (hrec.and (hG.and hw)).mono fun y hy hz => ?_
  have ht := Fuchsian.Infinitesimal.Equations.specializes_proj π
    ((B.M.mem_arithmeticClosure_iff_chart hj hy.1.1).mp hz)
  have he' := hy.2.2 ht
  change g (s (B.M.chart j y ∘ π)) 0 = 0 at he'
  rw [show s (B.M.chart j y ∘ π) = B.M.chart j y from hy.1.2, ←hy.2.1] at he'
  exact he'

/-- For scalar incidences, even a pointwise cover by arbitrary proper
arithmetic subsets suffices for descent of all special subvarieties. -/
theorem arithmeticSpecials_of_coverage (V : Variation B.M r) (hB : B.M.StableOverAlgebraics)
    (hd : ∀ x, V.dimPointLie x ≠ V.data.g (whole B.X) → B.M.arithmeticClosure {x} ≠ univ)
    (h : ∀ x, DetectsAt (B := B) V x) : V.ArithmeticSpecials (B := B) := by
  apply (Variation.arithmeticSpecials_iff_point_envelope hB).mpr
  intro x
  obtain ⟨F, hF, hr⟩ := h x
  have hp : B.M.Near x (fun y => ∀ f ∈ F, y ∈ B.M.arithmeticClosure {x} → f y = 0) := by
    apply (B.M.eventually_point_iff x (fun t =>
      ∀ f ∈ F, B.M.value t ∈ B.M.arithmeticClosure {x} → f (B.M.value t) = 0)).mp
    apply (eventually_all_finset F).mpr
    intro f hf
    apply (B.M.eventually_point_iff x _).mpr
    obtain ⟨ha, hx, he|he⟩ := hF f hf
    · exact he.mono fun _ hz _ => hz
    exact persists_on_model hB ha hx (he.mono fun y hy hz => hd y (hy hz))
  let Z := hB.envelope (point x)
  have hx : x ∈ (Z : Set B.X) := hB.le_envelope (point x) (mem_singleton x)
  obtain ⟨y, hy, _, hu, _, _, hv, _⟩ := V.exists_max_group_near_smooth B.smooth hx (V.covers x) (hr.and hp)
  exact le_antisymm ((V.domain_isGreatest Z).2 ⟨x, hx, rfl⟩)
    (hv.ge.trans (hu.1 fun f hf => hu.2 f hf hy))

end
end ZilberPink.Coordinates.ScalarIncidence

/-!
## Descent of ternary special subvarieties on arithmetic bases

No hypothesis on isotropic vectors or preservation of individual
ideals by loops is needed. Descent on the original variation uses
the hypothesis that monodromy accounts for the ambient orbit rank.
-/

namespace ZilberPink.Coordinates.SpinProduct
open Set Fuchsian.SpinSquare.Dimension
noncomputable section
variable {A : ModelObj} {r : ℕ} {V : Variation A.M r} {z : A.X} {D : V.MonodromySplit A.smooth z}

theorem moving_arithmetic (h : TernaryIdeals (A := A) D) (ha : A.M.StableOverAlgebraics) :
    D.moving.variation.ArithmeticSpecials (B := A) := by
  obtain ⟨w, E, ht, hm⟩ := full_moving h
  exact ScalarIncidence.arithmeticSpecials_of_coverage D.moving.variation ha
    (fun _ hn hx => hn (ternary_generic_point ha ht hm.orbitFromMonodromy hx)) h.detects

open private preserves_moving from ZilberPink.TernaryHeight.Envelopes

theorem HasTernaryIdeals.arithmetic (h : HasTernaryIdeals (B := A) V)
    (ha : A.M.StableOverAlgebraics) (hm : V.OrbitFromMonodromy) :
    V.ArithmeticSpecials (B := A) := by
  obtain ⟨_, D, ht⟩ := h
  exact (preserves_moving D hm).specials (moving_arithmetic ht ha)

theorem FullTernary.arithmetic (h : FullTernary (A := A) V) (ha : A.M.StableOverAlgebraics) :
    V.ArithmeticSpecials (B := A) := by
  obtain ⟨z, D, ht, hm⟩ := h
  exact HasTernaryIdeals.arithmetic ⟨z, D, ht⟩ ha hm.orbitFromMonodromy

theorem HasTernaryIdeals.square_arithmetic (h : HasTernaryIdeals (B := A) V)
    (ha : A.M.StableOverAlgebraics) (hm : V.OrbitFromMonodromy) :
    PairDrop.SquareSpecials (B := A) V.asWeighted := by
  obtain ⟨_, D, ht⟩ := h
  have he := full_moving ht
  apply (preserves_moving D hm).square_specials
  exact (he.external he rfl).arithmetic (A.M.stableOverAlgebraics_segre A.M ha ha)

theorem HasTernaryIdeals.power_arithmetic (h : HasTernaryIdeals (B := A) V)
    (ha : A.M.StableOverAlgebraics) (hm : V.OrbitFromMonodromy)
    (B : ModelObj) (hb : B.M.StableOverAlgebraics) (n : ℕ) :
    (B.joint A V.asWeighted n).V.ArithmeticSpecials (B := B.power A n) :=
  PairDrop.power_arithmetic _ ha (h.square_arithmetic ha hm) B hb n

end
end ZilberPink.Coordinates.SpinProduct
