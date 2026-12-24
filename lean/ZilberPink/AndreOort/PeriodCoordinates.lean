import ZilberPink.CompactCounts.Dependence
import ZilberPink.CorrespondencePointCountable
import ZilberPink.HeckeExcessDense
import ZilberPink.PeriodBounds.Dependence
import ZilberPink.PeriodBounds.Loci
import ZilberPink.PeriodBounds.Moving
import ZilberPink.PeriodBounds.Periods
import ZilberPink.PointSliceAffine
import ZilberPink.TriangleCuspEquations
import ZilberPink.UpperChartsLegendre

/-!
# Lifting modular periods to a regular flag frame

Equality of modular invariants along a plot selects one change of periods
on the entire germ, even over the branch values of the modular invariant.
-/

namespace ZilberPink.Legendre.HeckeExcess

open Set Filter Coordinates TriangleCusp ModelObj Factors AffineLine HorizontalDimension HodgeSum
open scoped Topology MatrixGroups
noncomputable section

variable {C : ModelObj} {k d : ℕ} {g : Vec d → C.X}

private theorem modular_germ {u v : Vec d → ℂ} (hu : AnalyticAt ℂ u 0) (hv : AnalyticAt ℂ v 0)
    (he : ∀ᶠ t in 𝓝 0, 0 < (u t).im ∧ 0 < (v t).im ∧ Delta.J (u t) = Delta.J (v t)) :
    ∃ A : SL(2,ℤ), ∀ᶠ t in 𝓝 0, CM.row A (v t) 0 = u t * CM.row A (v t) 1 := by
  letI : Countable CM.MatZ := inferInstanceAs (Countable (Fin 2 → Fin 2 → ℤ))
  letI : Countable SL(2,ℤ) := Subtype.val_injective.countable
  let p (A : SL(2,ℤ)) (t : Vec d) := CM.row A (v t) 0 - u t * CM.row A (v t) 1
  have ha : ∀ᶠ t in 𝓝 0, ∀ A, AnalyticAt ℂ (p A) t := by
    filter_upwards [hu.eventually_analyticAt,hv.eventually_analyticAt] with t hu' hv' A
    have hr (i) : AnalyticAt ℂ (fun s => CM.row A (v s) i) t :=
      (analyticAt_const.mul hv').add analyticAt_const
    exact (hr 0).sub (hu'.mul (hr 1))
  have hb : ∀ᶠ t in 𝓝 0, ∃ A, p A t = 0 := by
    filter_upwards [he] with t ht
    obtain ⟨A,hA⟩ := (Delta.J_eq_iff ht.1 ht.2.1).mp ht.2.2
    have hn : 0 < (A : CM.MatZ).det := by rw [A.property]; exact zero_lt_one
    exact ⟨A,sub_eq_zero.mpr ((div_eq_iff (CM.row_ne hn ht.2.1)).mp hA)⟩
  obtain ⟨A,hA⟩ := ComplexGerms.exists_eventually_eq_zero_of_countable p ha hb
  exact ⟨A,hA.mono fun _ ht => sub_eq_zero.mp ht⟩

private theorem line_lift {f : C.X → line.X} (hf : C.M.RegularInCharts line.M f)
    {L : C.X → ℂ} (hL : Scalar C L) (hg : C.M.Plot g)
    (he : ∀ᶠ t in 𝓝 0, 0 < (L (g t)).im ∧ Delta.J (L (g t)) + 768 = jInvariant (coord (f (g t)))) :
    ∃ S : C.X → Mat 2, RegularMatrix C S ∧ (∀ y, (S y).det ≠ 0) ∧ FlagLift (standard.V.pullback hf) S g := by
  let U := usual.charts
  let a := f (g 0)
  let u := U.value a ∘ f ∘ g
  have ha := hf.preservesPlots hg
  have hb := ha.eventually_of_near (U.openPatch a a (U.covers a))
  have hu : AnalyticAt ℂ u 0 := U.analytic a d _ ha (U.covers a)
  obtain ⟨A,hA⟩ := modular_germ hu (hL.analytic hg) (by
    filter_upwards [hb,he] with t ht he'
    have hj : Delta.J (u t) + 768 = jInvariant (coord (f (g t))) := by
      have hh := Delta.J_patch (usual.sheet a) ht
      change Delta.J (u t) + 768 = jInvariant (coord (f (g t)) - 0) at hh
      rwa [sub_zero] at hh
    exact ⟨U.pos _ _ ht,he'.1,add_right_cancel (hj.trans he'.2.symm)⟩)
  let B := (A : CM.MatZ).map (Int.castRingHom ℂ)
  let F (y : C.X) := UpperCharts.frame (L y) (L y + 1)
  let S (y : C.X) := B * F y
  have hF : RegularMatrix C F := by
    intro i j
    fin_cases i <;> fin_cases j
    · exact hL
    · exact hL.add (Scalar.const C 1)
    all_goals exact Scalar.const C 1
  have hd (y) : (S y).det ≠ 0 := by
    have hh : B.det = 1 := by
      rw [show B = (Int.castRingHom ℂ).mapMatrix (A : CM.MatZ) from rfl,←RingHom.map_det,A.property,map_one]
    simp [S,Matrix.det_mul,hh,F,UpperCharts.det_frame]
  refine ⟨S,(RegularMatrix.const C B).mul hF,hd,?_⟩
  filter_upwards [hb,hA] with t ht he' p
  have hs (i) : S (g t) i 0 = CM.row A (L (g t)) i := by
    simp [S,B,F,UpperCharts.frame,Matrix.mul_apply,Fin.sum_univ_two,CM.row]
  have hr : S (g t) 0 0 = u t * S (g t) 1 0 := by rw [hs,hs]; exact he'
  refine UpperCharts.same_steps (hd _) (UpperCharts.polarized (U.pos _ _ ht)).basis ?_ p
  ext v
  exact (UpperCharts.step_one_frame (hd _) hr v).trans (U.step_variation _ _ v).symm

private theorem regular_block {r s : ℕ} {M : C.X → Mat r} {N : C.X → Mat s}
    (hM : RegularMatrix C M) (hN : RegularMatrix C N) :
    RegularMatrix C (fun y => block (M y) (N y)) := by
  intro i j
  induction i using Fin.addCases <;> induction j using Fin.addCases <;>
    simp only [block_ll,block_lr,block_rl,block_rr]
  · exact hM _ _
  · exact Scalar.const C 0
  · exact Scalar.const C 0
  exact hN _ _

/-- A regular lift of the individual modular parameters gives a regular
invertible frame for the actual Hodge filtration along the plot. -/
theorem modular_flag_lift {f : C.X → (power k).X} (hf : C.M.RegularInCharts (power k).M f)
    {L : Fin k → C.X → ℂ} (hL : ∀ i, Scalar C (L i)) (hg : C.M.Plot g)
    (he : ∀ᶠ t in 𝓝 0, ∀ i, 0 < (L i (g t)).im ∧
      Delta.J (L i (g t)) + 768 = jInvariant (parameters (f (g t)) i)) :
    ∃ S : C.X → Mat (joint k).r, RegularMatrix C S ∧ (∀ y, (S y).det ≠ 0) ∧
      FlagLift ((joint k).V.pullback hf) S g := by
  induction k with
  | zero =>
    refine ⟨fun _ => 1,RegularMatrix.const C 1,fun _ => by simp,?_⟩
    exact Eventually.of_forall fun t p => congrArg (fun A : Mat 0 => step _ A p) (Subsingleton.elim _ _)
  | succ k ih =>
    obtain ⟨M,hM,hm,hl⟩ := line_lift (((power k).M.regular_snd line.M).comp hf) (hL 0) hg
      (he.mono fun _ h => h 0)
    obtain ⟨N,hN,hn,hr⟩ := ih (((power k).M.regular_fst line.M).comp hf) (fun i => hL i.succ)
      (he.mono fun _ h i => h i.succ)
    rw [show TriangleCusp.joint (k+1) = _ from origin.joint_succ line standard k]
    refine ⟨fun y => block (M y) (N y),regular_block hM hN,?_,?_⟩
    · intro y
      change (block (M y) (N y)).det ≠ 0
      rw [block_det]
      exact mul_ne_zero (hm y) (hn y)
    filter_upwards [hl,hr] with t ht ht' p
    ext v
    exact (mem_step _ _ _ _ _ p).trans ((and_congr (Set.ext_iff.mp (ht p) _) (Set.ext_iff.mp (ht' p) _)).trans
      (mem_step _ _ _ _ _ p).symm)

end
end ZilberPink.Legendre.HeckeExcess

/-!
## Dimension of the ordered roots of quadratics along a germ

A field derivation killing the sum and product kills both roots,
including at a repeated root. This bounds the dimension added by
recording the two roots in an affine factor.
-/

namespace ZilberPink.Coordinates.HorizontalDimension.Vieta

open Set Filter Module ArithmeticDerivation Legendre.TriangleCusp
open scoped Topology
noncomputable section

variable {B : ModelObj} {d k q : ℕ}

private theorem kills_roots (δ : ArithmeticDerivation) {a b : ℂ}
    (hs : δ (a + b) = 0) (hp : δ (a * b) = 0) : δ a = 0 ∧ δ b = 0 := by
  rw [map_add] at hs
  have ha : δ a = 0 := by
    by_cases he : a = b
    · rw [← he] at hs
      linear_combination hs / 2
    rw [δ.leibniz, smul_eq_mul, smul_eq_mul] at hp
    have hz : (a - b) * δ a = 0 := by linear_combination a * hs - hp
    exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr he)
  exact ⟨ha, by simpa only [ha, zero_add] using hs⟩

private theorem roots_bound (A : Set ℂ) {a b h : Vec k} {w : Vec (k+k)}
    (he : ∀ i, a i + b i = w (Fin.castAdd k i) ∧ a i * b i = h i * w (Fin.natAdd k i)) :
    finrank ℂ (directions (A ∪ range h) (Fin.append a b)) ≤ finrank ℂ (directions A w) := by
  let D := A ∪ range h
  let c := Fin.append a b
  have hz : directions (D ∪ range w) c = ⊥ := by
    apply bot_unique
    rintro _ ⟨δ,hδ,rfl⟩
    have hh (i) : δ (h i) = 0 := hδ _ (Or.inl (Or.inr (mem_range_self i)))
    have hw (i) : δ (w i) = 0 := hδ _ (Or.inr (mem_range_self i))
    have ha (i) : δ (a i) = 0 ∧ δ (b i) = 0 :=
      kills_roots δ (by rw [(he i).1, hw]) (by simp [(he i).2, δ.leibniz, hh, hw])
    change δ ∘ c = 0
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simpa only [Function.comp_apply, c, Fin.append_left, Pi.zero_apply] using (ha j).1
    simpa only [Function.comp_apply, c, Fin.append_right, Pi.zero_apply] using (ha j).2
  let j : Fin (k+k) → Fin ((k+k)+(k+k)) := Fin.natAdd (k+k)
  have hr := Submodule.finrank_map_le (selectCoords j) (directions D (Fin.append w c))
  have hc : Fin.append w c ∘ j = c := funext fun i => Fin.append_right _ _ i
  rw [← directions_pull, hc] at hr
  have hb := append_bound D w c
  rw [hz, finrank_bot, add_zero] at hb
  exact (hr.trans hb).trans (Submodule.finrank_mono (directions_anti subset_union_left w))

variable {x : Vec d → B.X} {z t : Vec d → Vec k} {w : Vec d → Vec (k+k)} {h : Vec k}

private theorem analytic_pair (hz : AnalyticAt ℂ z 0) (ht : AnalyticAt ℂ t 0) :
    AnalyticAt ℂ (fun u => Fin.append (z u) (t u)) 0 := by
  refine analyticAt_pi_iff.mpr fun i => Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simpa only [Fin.append_left] using analyticAt_pi_iff.mp hz j
  simpa only [Fin.append_right] using analyticAt_pi_iff.mp ht j

theorem pair_dim (hz : AnalyticAt ℂ z 0) (ht : AnalyticAt ℂ t 0)
    (he : ∀ᶠ u in 𝓝 0, ∀ i, z u i + t u i = w u (Fin.castAdd k i) ∧
      z u i * t u i = h i * w u (Fin.natAdd k i)) (hd : DimAtMost (𝓝 0) w q) :
    DimAtMost (𝓝 0) (fun u => Fin.append (z u) (t u)) q := by
  obtain ⟨A, hA, hr⟩ := hd.exists_constants
  apply DimAtMost.of_directions (analytic_pair hz ht) (hA.union (finite_range h))
  filter_upwards [he,hr] with u he hr
  exact (roots_bound A he).trans hr

abbrev space (B : ModelObj) (k : ℕ) := B.product (target (k+k))

def joint (x : Vec d → B.X) (z t : Vec d → Vec k) (u : Vec d) : (space B k).X :=
  ⟨x u, into (Fin.append (z u) (t u))⟩

def project (a : (space B k).X) : B.X := a.fst

theorem regular (B : ModelObj) (k : ℕ) : (space B k).M.RegularInCharts B.M (project (B := B) (k := k)) :=
  B.M.regular_fst (target (k+k)).M

def coords (a : (space B k).X) : Vec (k+k) := AffinePrincipal.vec 1 a.snd

theorem coords_regular (B : ModelObj) (k : ℕ) (i : Fin (k+k)) :
    Scalar (space B k) (fun a => coords (B := B) (k := k) a i) :=
  (AffinePrincipal.sliceCoord_regular 1 one_ne_zero i).comp (B.M.regular_snd (target (k+k)).M)

theorem coords_joint (x : Vec d → B.X) (z t : Vec d → Vec k) (u : Vec d) :
    coords (joint (B := B) x z t u) = Fin.append (z u) (t u) :=
  PeriodAffine.coords_into _

def L (i : Fin k) (a : (space B k).X) : ℂ := coords (B := B) (k := k) a (Fin.castAdd k i)

theorem regular_L (B : ModelObj) (i : Fin k) : Scalar (space B k) (L (B := B) i) :=
  coords_regular B k (Fin.castAdd k i)

theorem L_joint (x : Vec d → B.X) (z t : Vec d → Vec k) (u : Vec d) (i : Fin k) :
    L i (joint (B := B) x z t u) = z u i := by rw [L, coords_joint, Fin.append_left]

theorem plot (hx : B.M.Plot x) (hz : AnalyticAt ℂ z 0) (ht : AnalyticAt ℂ t 0) :
    (space B k).M.Plot (joint (B := B) x z t) := by
  obtain ⟨j,hj⟩ := Segre.exists_nonzero (B.M.nonzero (x 0))
  let K := joint (B := B) x z t
  let M := (target (k+k)).M
  let j₀ : Fin (k+k+1) := 0
  let p := Segre.index j j₀
  have h := hx.eventually_of_near (B.M.near_of_isOpen (B.M.isOpen_chartDomain j) hj)
  have h₀ (u) : M.rep (K u).snd j₀ ≠ 0 := AffinePrincipal.nonzero _ _
  have hp : ∀ᶠ u in 𝓝 0, (space B k).M.rep (K u) p ≠ 0 :=
    h.mono fun u hu => (B.M.segre_nonzero_iff M).mpr ⟨hu, h₀ u⟩
  have he (u) : M.chart j₀ (K u).snd = Fin.cons 1 (Fin.append (z u) (t u)) :=
    AffinePrincipal.chart_into _ _
  have hs : AnalyticAt ℂ (fun u => M.chart j₀ (K u).snd) 0 := by
    simp_rw [he]
    refine analyticAt_pi_iff.mpr fun i => Fin.cases ?_ (fun l => ?_) i
    · simpa only [Fin.cons_zero] using (analyticAt_const : AnalyticAt ℂ (fun _ : Vec d => (1:ℂ)) 0)
    simpa only [Fin.cons_succ] using analyticAt_pi_iff.mp (analytic_pair hz ht) l
  exact ⟨p,hp,(Segre.analyticAt_tensor (hx.analytic_chart hj) hs).congr
    (.of_forall fun u => (B.M.segre_chart M (K u) j j₀).symm)⟩

theorem immersive (hx : B.M.Plot x) (hz : AnalyticAt ℂ z 0) (ht : AnalyticAt ℂ t 0)
    {j : Fin B.n} (hj : B.M.rep (x 0) j ≠ 0)
    (hd : Function.Injective (fderiv ℂ (fun u => (B.M.chart j (x u), z u, t u)) 0)) :
    Immersive (B := space B k) (joint (B := B) x z t) := by
  let K := joint (B := B) x z t
  let M := (target (k+k)).M
  let j₀ : Fin (k+k+1) := 0
  let p := Segre.index j j₀
  let F : Vec d → Vec (B.n*(k+k+1)) := (space B k).M.chart p ∘ K
  have h₀ (u) : M.rep (K u).snd j₀ ≠ 0 := AffinePrincipal.nonzero _ _
  have hp : (space B k).M.rep (K 0) p ≠ 0 := (B.M.segre_nonzero_iff M).mpr ⟨hj,h₀ 0⟩
  have hf : AnalyticAt ℂ F 0 := (plot hx hz ht).analytic_chart hp
  let C : Vec (B.n*(k+k+1)) → Vec B.n × Vec k × Vec k := fun v =>
    (Segre.col j₀ v, fun i => Segre.row j v (Fin.castAdd k i).succ, fun i => Segre.row j v (Fin.natAdd k i).succ)
  have hc : AnalyticAt ℂ C (F 0) :=
    (Segre.analyticAt_restrict (fun i => Segre.index i j₀) _).prod
      ((Segre.analyticAt_restrict (fun i : Fin k => Segre.index j (Fin.castAdd k i).succ) _).prod
        (Segre.analyticAt_restrict (fun i : Fin k => Segre.index j (Fin.natAdd k i).succ) _))
  have hrec : C ∘ F =ᶠ[𝓝 0] fun u => (B.M.chart j (x u), z u, t u) := by
    filter_upwards [hx.eventually_of_near (B.M.near_of_isOpen (B.M.isOpen_chartDomain j) hj)] with u hu
    refine Prod.ext (B.M.segre_chart_col M (h₀ u)) ?_
    have hr : Segre.row j (F u) = Fin.cons 1 (Fin.append (z u) (t u)) :=
      (B.M.segre_chart_row M (u := K u) (j := j₀) hu).trans (AffinePrincipal.chart_into _ _)
    simp only [Function.comp_apply, C, hr, Fin.cons_succ, Fin.append_left, Fin.append_right]
  have hder := (hc.differentiableAt.hasFDerivAt.comp 0 hf.differentiableAt.hasFDerivAt).congr_of_eventuallyEq
    hrec.symm
  refine ⟨p,hp,fun a b hab => ?_⟩
  exact hd ((DFunLike.congr_fun hder.fderiv a).trans
    ((congrArg (fderiv ℂ C (F 0)) hab).trans (DFunLike.congr_fun hder.fderiv b).symm))

theorem dimension {Y : Subvariety B.X} {Z : Subvariety (space B k).X}
    (hZ : Locus (B := space B k) (joint (B := B) x z t) Z) (hY : Locus (B := B) x Y)
    (hz : AnalyticAt ℂ z 0) (ht : AnalyticAt ℂ t 0)
    (he : ∀ᶠ u in 𝓝 0, ∀ i, z u i + t u i = w u (Fin.castAdd k i) ∧
      z u i * t u i = h i * w u (Fin.natAdd k i)) (hd : DimAtMost (𝓝 0) w q) :
    sdim Z ≤ sdim Y + q := by
  obtain ⟨U, hU, b, hb⟩ := pair_dim hz ht he hd
  let K := joint (B := B) x z t
  let V := U ∩ K ⁻¹' (Z : Set (space B k).X)
  have hV : V ∈ 𝓝 0 := inter_mem hU hZ.lands
  have hc : closure (K '' V) = (Z : Set (space B k).X) :=
    (closure_minimal (image_subset_iff.mpr inter_subset_right) Z.isClosed).antisymm
      (hZ.minimal _ isClosed_closure (Filter.mem_of_superset hV fun _ hu => subset_closure ⟨_,hu,rfl⟩))
  rw [← (hZ.image (regular B k)).unique hY]
  apply sdim_le_add_of_dependent (b := b) (regular B k) (coords_regular B k)
    (fun _ _ _ _ e => ProjectiveModel.Product.ext (congrArg Prod.fst e)
      (AffinePrincipal.vec_injective 1 (congrArg Prod.snd e))) hc
  intro J hJ
  obtain ⟨f,hf,hdf,hv,hf'⟩ := hb J hJ
  refine ⟨f,hf,hdf,hv,?_⟩
  rintro ⟨_,u,hu,rfl⟩
  change MvPolynomial.eval (coords (joint (B := B) x z t u)) f = 0
  rw [coords_joint]
  exact hf' ⟨u,hu.1⟩

end
end ZilberPink.Coordinates.HorizontalDimension.Vieta

/-!
## A dimension obstruction at an optimal point

If the base plot moves, its algebraic locus has monodromy orbit
dimension strictly larger than its dimension. The additional period
coordinates would then require more algebraic parameters than the
number of analytic variables.
-/

namespace ZilberPink.Legendre.HeckeExcess

open Set Filter Coordinates TriangleCusp HorizontalDimension
open scoped Topology
noncomputable section

variable {k d q : ℕ} {Y : Subvariety (power k).X} {x : Vec d → (power k).X}
  {z t : Vec d → Vec k} {w : Vec d → Vec (k+k)} {h : Vec k} {j : Fin (power k).n}

/-- Optimality suffices for the exclusion, even if the central
parameters are not all CM. -/
theorem cm_germ (hx : (power k).M.Plot x) (hz : AnalyticAt ℂ z 0) (ht : AnalyticAt ℂ t 0)
    (he : ∀ᶠ u in 𝓝 0, ∀ i, z u i + t u i = w u (Fin.castAdd k i) ∧
      z u i * t u i = h i * w u (Fin.natAdd k i)) (hd : DimAtMost (𝓝 0) w q)
    (ho : point (x 0) ∈ optima (joint k).V.data.e (inside (Y : Set (power k).X)))
    (hy : ∀ᶠ u in 𝓝 0, x u ∈ (Y : Set (power k).X))
    (hm : ∀ᶠ u in 𝓝 0, ∀ i, 0 < (z u i).im ∧ Delta.J (z u i) + 768 = jInvariant (parameters (x u) i))
    (hj : (power k).M.rep (x 0) j ≠ 0)
    (hi : Function.Injective (fderiv ℂ (fun u => ((power k).M.chart j (x u), z u, t u)) 0))
    (hq : q ≤ d) :
    ∀ᶠ u in 𝓝 0, x u = x 0 := by
  by_contra hn
  let B := power k
  let V := (joint k).V
  let f := Vieta.regular B k
  have hg := Vieta.plot hx hz ht
  obtain ⟨W,hW⟩ := exists_locus hx
  obtain ⟨Z,hZ⟩ := exists_locus hg
  have hlt : point (x 0) < W := by
    refine lt_of_le_of_ne (singleton_subset_iff.mpr hW.lands.self_of_nhds) ?_
    exact fun h => hn (hW.lands.mono fun _ hu => h.ge hu)
  have hc := ho.2 W (hW.minimal _ Y.isClosed hy) hlt
  rw [V.source_defect_point,V.source_defect_sdim] at hc
  obtain ⟨Q⟩ := B.exists_smoothPiece W
  obtain ⟨a,_⟩ := (whole Q.B.X).isIrreducible.1
  obtain ⟨N,_,hr⟩ := arc_moving_loss V hx hW Q a
  have hp := Filtered.rank_nonneg (parabolicSpace V.label (V.H (x 0) (x 0))) (V.pointLieSpace (x 0) ⊓ N)
  obtain ⟨S,hS,hs,hf⟩ := modular_flag_lift f (Vieta.regular_L B) hg (by
    filter_upwards [hm] with u hu i
    rw [Vieta.L_joint]
    exact hu i)
  have hlo := lift_bound (V := V) f hS hs hg (Vieta.immersive hx hz ht hj hi) hf hZ hW Q a
  have hhi := Vieta.dimension hZ hW hz ht he hd
  omega

end
end ZilberPink.Legendre.HeckeExcess
