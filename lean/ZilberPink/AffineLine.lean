import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import ZilberPink.AnalyticCover

/-!
# The affine line and its nonempty Zariski open subsets

For a finite set `F` of complex numbers, the model on its complement
uses representatives `[1, z]`. The Zariski topology is cofinite.
In the classical topology a single open connected parameter region
covers the base. Taking `F = ∅` gives the entire affine line.
-/

namespace ZilberPink.Coordinates.AffineLine

open Filter Set
open scoped Topology

/-- The complement of the deleted points with its Zariski topology. -/
abbrev Space (F : Finset ℂ) := CofiniteTopology ↥((F : Set ℂ)ᶜ)

instance (F : Finset ℂ) : IrreducibleSpace (Space F) := by
  haveI : Infinite ↥((F : Set ℂ)ᶜ) := infinite_coe_iff.mpr F.finite_toSet.infinite_compl
  infer_instance

variable {F : Finset ℂ}

/-- The ordinary affine coordinate. -/
def coord (x : Space F) : ℂ := (CofiniteTopology.of.symm x).val

theorem coord_injective : Function.Injective (coord (F := F)) :=
  Subtype.val_injective.comp CofiniteTopology.of.symm.injective

theorem coord_notMem (x : Space F) : coord x ∉ F :=
  (CofiniteTopology.of.symm x).property

/-- The point with affine coordinate `z`. -/
def of (z : ℂ) (h : z ∉ F) : Space F := CofiniteTopology.of ⟨z, h⟩

@[simp] theorem coord_of (z : ℂ) (h : z ∉ F) : coord (of z h) = z := rfl

/-- The cone over a finite set together with the point at infinity. -/
private def excluded (S : Finset ℂ) : Set (Vec 2) :=
  {v | v 0 = 0 ∨ ∃ z ∈ S, v 1 = z * v 0}

private theorem excluded_cone (S : Finset ℂ) : AlgebraicCone (excluded S) := by
  let p : MvPolynomial (Fin 2) ℂ :=
    MvPolynomial.X 0 * ∏ z ∈ S, (MvPolynomial.X 1 - MvPolynomial.C z * MvPolynomial.X 0)
  refine ⟨⟨{p}, ?_⟩, ?_⟩
  · ext v
    simp [excluded, p, Finset.prod_eq_zero_iff, sub_eq_zero]
  · rintro v (hv | ⟨z, hz, hv⟩) a _
    · left
      simp [hv]
    · right
      exact ⟨z, hz, by simp [hv, mul_left_comm]⟩

private theorem univ_cone : AlgebraicCone (univ : Set (Vec 2)) :=
  ⟨⟨∅, by simp⟩, by simp⟩

@[simp] private theorem repr_mem_excluded (S : Finset ℂ) (z : ℂ) :
    ![1, z] ∈ excluded S ↔ z ∈ S := by
  simp [excluded]

/-- Restriction of a projective equation to the affine chart. -/
private noncomputable def restrict (p : MvPolynomial (Fin 2) ℂ) : Polynomial ℂ :=
  MvPolynomial.eval₂ Polynomial.C ![1, Polynomial.X] p

private theorem eval_restrict (p : MvPolynomial (Fin 2) ℂ) (z : ℂ) :
    (restrict p).eval z = MvPolynomial.eval ![1, z] p := by
  change Polynomial.evalRingHom z (MvPolynomial.eval₂ _ _ p) = _
  rw [MvPolynomial.eval₂_comp_left]
  have h₁ : (Polynomial.evalRingHom z).comp Polynomial.C = RingHom.id _ := by
    ext a
    simp
  have h₂ : (Polynomial.evalRingHom z) ∘ ![1, Polynomial.X] = ![1, z] := by
    funext i
    fin_cases i <;> simp
  rw [h₁, h₂]
  rfl

private theorem closed_equation (p : MvPolynomial (Fin 2) ℂ) :
    IsClosed {x : Space F | MvPolynomial.eval ![1, coord x] p = 0} := by
  simp_rw [← eval_restrict]
  by_cases h : restrict p = 0
  · simp [h]
  · exact ((Polynomial.finite_setOf_isRoot h).preimage coord_injective.injOn).isClosed

/-- The standard open affine chart in the projective line, with `F` removed. -/
noncomputable def model (F : Finset ℂ) : ProjectiveModel (Space F) 2 where
  rep x := ![1, coord x]
  nonzero x he := by
    have h := congrFun he 0
    simp at h
  injective x y a _ he := by
    have ha : a = 1 := by simpa using (congrFun he 0).symm
    exact coord_injective (by simpa [ha] using congrFun he 1)
  locallyClosed := by
    refine ⟨univ, excluded F, univ_cone, excluded_cone _, fun v _ => ?_⟩
    constructor
    · rintro ⟨_, hv⟩
      have h₀ : v 0 ≠ 0 := fun h => hv (.inl h)
      have hz : v 1 / v 0 ∉ F :=
        fun h => hv (.inr ⟨_, h, (div_mul_cancel₀ _ h₀).symm⟩)
      refine ⟨of _ hz, v 0, h₀, ?_⟩
      funext i
      fin_cases i <;> simp [mul_div_cancel₀ _ h₀]
    · rintro ⟨x, a, ha, rfl⟩
      refine ⟨mem_univ _, ?_⟩
      rintro (he | ⟨z, hz, he⟩)
      · exact ha (by simpa using he)
      · have h : coord x = z := mul_left_cancel₀ ha (by simpa [mul_comm z] using he)
        exact coord_notMem x (h.symm ▸ hz)
  closed_iff A := by
    classical
    constructor
    · intro h
      rcases CofiniteTopology.isClosed_iff.mp h with rfl | hA
      · exact ⟨univ, univ_cone, rfl⟩
      · refine ⟨excluded (hA.image coord).toFinset, excluded_cone _, ?_⟩
        ext x
        simp [coord_injective.eq_iff]
    · rintro ⟨_, ⟨⟨E, rfl⟩, _⟩, rfl⟩
      change IsClosed {x : Space F | ∀ p ∈ E, MvPolynomial.eval ![1, coord x] p = 0}
      simp_rw [setOf_forall]
      exact isClosed_iInter fun p => isClosed_iInter fun _ => closed_equation p

private theorem height_proper (Z : Subvariety (Space F)) (hZ : Z < whole (Space F)) :
    Order.height Z = 0 := by
  have hf : (Z : Set (Space F)).Finite :=
    (CofiniteTopology.isClosed_iff.mp Z.isClosed).resolve_left
      (fun he => hZ.ne (TopologicalSpace.IrreducibleCloseds.ext he))
  apply Order.height_eq_zero.mpr
  intro Y hY
  let D := (Z : Set (Space F)) \ (Y : Set (Space F))
  have hD : IsClosed D := (hf.subset (show D ⊆ (Z : Set _) from fun _ hx => hx.1)).isClosed
  have hcov : (Z : Set (Space F)) ⊆ (Y : Set (Space F)) ∪ D := by
    intro x hx
    by_cases hy : x ∈ Y
    · exact Or.inl hy
    · exact Or.inr ⟨hx, hy⟩
  rcases isPreirreducible_iff_isClosed_union_isClosed.mp Z.isIrreducible.2
      _ _ Y.isClosed hD hcov with h | h
  · exact h
  · obtain ⟨y, hy⟩ := Y.isIrreducible.nonempty
    exact ((h (hY hy)).2 hy).elim

theorem height_whole (F : Finset ℂ) : Order.height (whole (Space F)) = 1 := by
  apply le_antisymm
  · apply (Order.height_le_coe_iff (n := 1)).mpr
    intro Z hZ
    simp [height_proper Z hZ]
  · haveI : Infinite ↥((F : Set ℂ)ᶜ) := infinite_coe_iff.mpr F.finite_toSet.infinite_compl
    let x : Space F := Classical.arbitrary _
    let Z : Subvariety (Space F) := ⟨{x}, isIrreducible_singleton, isClosed_singleton⟩
    have hZ : Z < whole (Space F) := by
      apply lt_of_le_of_ne (le_whole Z)
      intro h
      have he : {x} = (univ : Set (Space F)) :=
        congrArg (fun W : Subvariety (Space F) => (W : Set (Space F))) h
      exact infinite_univ (he ▸ finite_singleton x)
    simpa [height_proper Z hZ] using Order.height_add_one_le hZ

theorem sdim_whole (F : Finset ℂ) : sdim (whole (Space F)) = 1 := by
  simp [sdim, height_whole]

@[simp] theorem rep_zero (x : Space F) : (model F).rep x 0 = 1 := rfl

@[simp] theorem chart_zero (x : Space F) : (model F).chart 0 x = ![1, coord x] := by
  funext i
  simp [ProjectiveModel.chart, model]

/-- The parameter domain in the Euclidean topology. -/
def domain (F : Finset ℂ) : Set (Vec 1) := {t | t 0 ∉ F}

@[simp] theorem domain_empty : domain ∅ = univ := by simp [domain]

theorem isOpen_domain (F : Finset ℂ) : IsOpen (domain F) :=
  F.finite_toSet.isClosed.isOpen_compl.preimage
    (show Continuous (fun t : Vec 1 => t 0) from continuous_apply 0)

theorem isConnected_domain (F : Finset ℂ) : IsConnected (domain F) := by
  have hc : IsConnected ((F : Set ℂ)ᶜ) :=
    Set.Countable.isConnected_compl_of_one_lt_rank (by simp)
      F.finite_toSet.countable
  let g : ℂ → Vec 1 := fun z _ => z
  have he : domain F = g '' ((F : Set ℂ)ᶜ) := by
    ext t
    constructor
    · intro h
      exact ⟨t 0, h, funext (fun i => congrArg t (Subsingleton.elim 0 i))⟩
    · rintro ⟨z, hz, rfl⟩
      exact hz
  rw [he]
  exact hc.image g (continuous_pi (fun _ => continuous_id)).continuousOn

private def sectionMap (t : Vec 1) : Vec 2 := ![1, t 0]

private theorem section_analytic (t : Vec 1) : AnalyticAt ℂ sectionMap t := by
  apply AnalyticAt.pi
  intro i
  fin_cases i
  · exact analyticAt_const
  · exact (ContinuousLinearMap.proj (R := ℂ) (0 : Fin 1)).analyticAt t

theorem smoothOfDim (F : Finset ℂ) : (model F).SmoothOfDim 1 := by
  intro x
  let idx : Fin 1 → Fin 2 := fun _ => 1
  refine ⟨0, by simp, idx, sectionMap, section_analytic _, ?_, ?_⟩
  · have hx : (model F).chart 0 x ∘ idx ∈ domain F := by
      simpa [domain, idx] using coord_notMem x
    filter_upwards [(isOpen_domain F).mem_nhds hx] with t ht
    refine ⟨?_, of _ ht, by simp, ?_⟩
    · exact funext (fun i => congrArg t (Subsingleton.elim 0 i))
    · simp [sectionMap]
  · exact ⟨0, by simp, univ, univ_mem, fun y _ _ => ⟨by simp, by simp [idx, sectionMap]⟩⟩

theorem smooth (F : Finset ℂ) : (model F).Smooth := by
  rw [ProjectiveModel.Smooth, height_whole]
  exact ⟨by simp, smoothOfDim F⟩

/-- The values outside the domain only serve to make the map total. -/
noncomputable def plot (F : Finset ℂ) (t : Vec 1) : Space F := by
  classical
  exact if h : t 0 ∉ F then of _ h else Classical.arbitrary _

theorem coord_plot {t : Vec 1} (ht : t ∈ domain F) : coord (plot F t) = t 0 := by
  rw [plot, dif_pos (show t 0 ∉ F from ht), coord_of]

theorem image_plot (F : Finset ℂ) : plot F '' domain F = univ := by
  apply Set.eq_univ_of_forall
  intro x
  let t : Vec 1 := fun _ => coord x
  have ht : t ∈ domain F := coord_notMem x
  exact ⟨t, ht, coord_injective (coord_plot ht)⟩

theorem plot_translate {t : Vec 1} (ht : t ∈ domain F) :
    (model F).Plot (fun v => plot F (t + v)) := by
  refine ⟨0, .of_forall (fun _ => by simp), ?_⟩
  have h : AnalyticAt ℂ (fun v : Vec 1 => t + v) 0 := analyticAt_const.fun_add analyticAt_id
  apply ((section_analytic _).comp h).congr
  have hm : domain F ∈ 𝓝 (t + 0) := by simpa using (isOpen_domain F).mem_nhds ht
  filter_upwards [h.continuousAt.preimage_mem_nhds hm] with v hv
  simp [sectionMap, coord_plot hv]

/-- For the affine line, the plot is defined and locally holomorphic everywhere. -/
theorem entire : Function.Surjective (plot ∅) ∧
    ∀ t : Vec 1, (model ∅).Plot (fun v => plot ∅ (t + v)) := by
  refine ⟨?_, fun t => plot_translate (by simp)⟩
  simpa [range_eq_univ] using image_plot ∅

private theorem cover_image (f : Vec 1 → Space F) (U : Set (Vec 1))
    (ho : IsOpen U) (hc : IsConnected U)
    (hp : ∀ t ∈ U, (model F).Plot (fun v => f (t + v))) :
    AnalyticCover (model F) (f '' U) := by
  let C : ConnectedPlotCover (f '' U) :=
    { index := Unit
      chart := fun _ => ⟨1, f, U⟩
      union_eq := iUnion_const _
      connected := fun _ _ => .refl }
  exact ⟨C, fun _ => ⟨ho, hc, hp⟩⟩

/-- Every irreducible closed subset has a connected analytic cover. -/
theorem analyticCover (F : Finset ℂ) (Z : Subvariety (Space F)) :
    AnalyticCover (model F) (Z : Set (Space F)) := by
  by_cases he : Z = whole (Space F)
  · subst Z
    change AnalyticCover (model F) univ
    rw [← image_plot F]
    exact cover_image _ _ (isOpen_domain F) (isConnected_domain F) (fun _ ht => plot_translate ht)
  · have hm : IsMin Z :=
      Order.height_eq_zero.mp (height_proper Z (lt_of_le_of_ne (le_whole Z) he))
    obtain ⟨x, hx⟩ := Z.isIrreducible.nonempty
    let Y : Subvariety (Space F) := ⟨{x}, isIrreducible_singleton, isClosed_singleton⟩
    have hY : Y ≤ Z := singleton_subset_iff.mpr hx
    rw [le_antisymm (hm hY) hY]
    change AnalyticCover (model F) {x}
    have heq : (fun _ : Vec 1 => x) '' univ = {x} := by simp
    rw [← heq]
    exact cover_image _ _ isOpen_univ isConnected_univ
      (fun _ _ => ⟨0, .of_forall (fun _ => by simp), analyticAt_const⟩)

end ZilberPink.Coordinates.AffineLine
