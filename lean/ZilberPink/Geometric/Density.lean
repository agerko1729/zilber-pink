import ZilberPink.Geometric.Centers
import ZilberPink.PeriodBounds.JointGraph
import ZilberPink.PeriodBounds.Frame
import ZilberPink.Geometric.Incidence
import ZilberPink.Geometric.FlagLines
import ZilberPink.PeriodBounds.Witnesses
import ZilberPink.PointBounds.Monodromy
import ZilberPink.GenericImmersion
import ZilberPink.Isolation.Slices

/-!
# Density and restricted monodromy

If members with small moving defect fill a dense subset of an
irreducible input, every nonempty relative open meets a member of
full Hodge orbit dimension satisfying the same bound. Any prescribed
finite list of periods can be required to move. See `weak_density`.
-/

/-! ## A common space of flat lifts and linear maps on the flag line -/

namespace ZilberPink.Coordinates.HorizontalDimension.FlagSpace
open Set Filter Matrix
open scoped Topology Matrix.Norms.Elementwise
noncomputable section

variable {B : ModelObj} {r d : ℕ} {V : Variation B.M r} (P : FlagEquation B V)

abbrev size := (r*r)*(r*r) + P.m * FlagLine.size V.label
abbrev extra := AffinePrincipal.obj (PeriodAffine.unit (size P)) one_ne_zero
abbrev base := B.product (extra P)
abbrev space := SolutionGraph.space (base P) P.m

def proj (x : (space P).X) := x.fst.fst
def params (x : (space P).X) : Vec (size P) := AffinePrincipal.vec _ x.fst.snd
def projD (z : Vec (size P)) : Mat (r*r) := fun i j =>
  z (Fin.castAdd _ (finProdFinEquiv (i,j)))
abbrev Table := Matrix (Fin P.m) (Fin (FlagLine.size V.label)) ℂ
def projR (z : Vec (size P)) : Table P := fun i j =>
  z (Fin.natAdd _ (finProdFinEquiv (i,j)))
def entry (D : Mat (r*r)) (R : Table P) : Vec (size P) :=
  Fin.append (fun j => D (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2) (fun j => R (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2)
abbrev frame (x : (space P).X) := SolutionGraph.matrix x
def col (x : (space P).X) : Vec P.m := (frame P x)⁻¹.mulVec (Pi.single P.col 1)
def rel (x y : (space P).X) : Mat P.m := (frame P x)⁻¹ * P.F (proj P x) (proj P y) * frame P y

@[simp] theorem entry_D (D : Mat (r*r)) (R : Table P) : projD P (entry P D R) = D := by
  ext i j
  simp only [projD,entry,Fin.append_left,Equiv.symm_apply_apply]

@[simp] theorem entry_R (D : Mat (r*r)) (R : Table P) : projR P (entry P D R) = R := by
  ext i j
  simp only [projR,entry,Fin.append_right,Equiv.symm_apply_apply]

theorem regular : (space P).M.RegularInCharts B.M (proj P) :=
  (B.M.regular_fst (extra P).M).comp (SolutionGraph.regular (base P) P.m)

theorem regular_params : ScalarVec (space P) (params P) :=
  fun i => (AffinePrincipal.sliceCoord_regular _ one_ne_zero i).comp
    ((B.M.regular_snd (extra P).M).comp (SolutionGraph.regular (base P) P.m))

theorem regular_col : ScalarVec (space P) (col P) := by
  have h := (SolutionGraph.regular_matrix (base P) P.m).inv SolutionGraph.unit
  exact (show ScalarVec (space P) (fun _ => (Pi.single P.col 1 : Vec P.m)) from
    fun _ => Scalar.const _ _).action h

theorem pfaffian : ∃ (n : ℕ) (u : Fin n → (space P).X → ℂ) (A : (space P).X → Fin n → Mat P.m),
    Pfaffian (space P) (rel P) u A := by
  obtain ⟨u,A,h⟩ := (P.system.pullback (regular P)).gauge (SolutionGraph.regular_matrix (base P) P.m) SolutionGraph.unit
  exact ⟨_,u,A,h⟩

theorem col_of_rel {x y : (space P).X} (h : rel P x y = 1) :
    (P.F (proj P x) (proj P y)).mulVec (Pi.single P.col 1) = (frame P x).mulVec (col P y) := by
  have hu (x : (space P).X) : IsUnit (frame P x).det := isUnit_iff_ne_zero.mpr (SolutionGraph.unit x)
  have ht := congrArg (fun z => frame P x * z * (frame P y)⁻¹) h
  simp only [rel,←Matrix.mul_assoc,mul_nonsing_inv _ (hu x),one_mul,mul_one] at ht
  rw [Matrix.mul_assoc,mul_nonsing_inv _ (hu y),mul_one] at ht
  rw [ht,col,mulVec_mulVec]

theorem exists_lift {g : Vec d → B.X} (hg : B.M.Plot g) (v : Vec (size P)) :
    ∃ k : Vec d → (space P).X, (space P).M.Plot k ∧ proj P ∘ k = g ∧
      (∀ t, params P (k t) = v) ∧ frame P (k 0) = 1 ∧ ∀ᶠ t in 𝓝 0, rel P (k 0) (k t) = 1 := by
  let F := P.F (g 0) ∘ g
  have hF : AnalyticAt ℂ F 0 := (P.system.equation g hg).1
  have h0 : F 0 = 1 := P.system.origin _
  have hd : (F 0).det ≠ 0 := by simp [h0]
  have ha : AnalyticAt ℂ (fun t => (F t)⁻¹) 0 := (analytic_inv_frame_at hd).comp hF
  have hG := (B.M.regular_mk_right (extra P).M (PeriodAffine.into v)).preservesPlots hg
  obtain ⟨k,hk,hg',hm⟩ := SolutionGraph.graph_of_plot (B := base P) hG ha (by simp [h0])
  have he (t) : proj P (k t) = g t := congrArg (fun z : (base P).X => z.fst) (congrFun hg' t)
  have hm₀ : frame P (k 0) = 1 := by simpa [h0] using hm.self_of_nhds
  refine ⟨k,hk,funext he,fun t => ?_,hm₀,?_⟩
  · have hv : (k t).fst.snd = PeriodAffine.into v :=
      congrArg (fun z : (base P).X => z.snd) (congrFun hg' t)
    rw [params,hv]
    exact PeriodAffine.coords_into v
  filter_upwards [hm,hF.continuousAt.eventually (continuous_id.matrix_det.continuousAt.eventually_ne hd)] with t ht hn
  change frame P (k t) = _ at ht
  rw [rel,hm₀,inv_one,one_mul,he,he,ht]
  exact mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hn)

end
end ZilberPink.Coordinates.HorizontalDimension.FlagSpace

/-! ## From a bounded orbit dimension to a regular incidence condition -/

namespace ZilberPink.Coordinates.HorizontalDimension.FlagSpace
open Set Filter Matrix GradeProjection
open scoped Topology Matrix.Norms.Elementwise
noncomputable section

variable {B : ModelObj} {r d : ℕ} {V : Variation B.M r} (P : FlagEquation B V)

def incidence (q : ℤ) : Set (space P).X :=
  orbitIncidence (B := space P) V.label V.weight q (col P) (projD P ∘ params P) (projR P ∘ params P)

theorem incidence_open {q : ℤ} (Y : Subvariety (space P).X)
    (hd : (Y : Set (space P).X) ⊆ closure ((Y : Set (space P).X) ∩ incidence P q)) :
    ∃ O, IsOpen O ∧ ((Y : Set (space P).X) ∩ O).Nonempty ∧ (Y : Set (space P).X) ∩ O ⊆ incidence P q :=
  open_in_orbitIncidence (regular_col P) (fun _ _ => regular_params P _) (fun _ _ => regular_params P _) hd

theorem lift_incidence {g : Vec d → B.X} (hg : B.M.Plot g) (D : Mat (r*r)) {q : ℤ}
    (h : ∀ᶠ t in 𝓝 0, let S := V.H (g 0) (g t)
      S.det ≠ 0 ∧ grade V.weight V.label S ∈ fixedSpace D ∧
        Filtered.rank (parabolicSpace V.label S) (fixedSpace D) ≤ q) :
    ∃ k : Vec d → (space P).X, (space P).M.Plot k ∧ proj P ∘ k = g ∧
      (∀ t, params P (k t) = params P (k 0)) ∧ (∀ᶠ t in 𝓝 0, rel P (k 0) (k t) = 1) ∧
      ∀ᶠ t in 𝓝 0, k t ∈ incidence P q := by
  let R := LinearMap.toMatrix' (P.R (g 0))
  let v := entry P D R
  obtain ⟨k,hk,he,hv,h₀,hr⟩ := exists_lift P hg v
  refine ⟨k,hk,he,fun t => (hv t).trans (hv 0).symm,hr,?_⟩
  filter_upwards [h,P.column hg,hr] with t ht hcol hr
  obtain ⟨c,hc,hw⟩ := hcol
  have hE (t) : proj P (k t) = g t := congrFun he t
  have hF := col_of_rel P hr
  rw [hE,hE,h₀,one_mulVec] at hF
  have hh : R.mulVec (FlagLine.generator V.label (V.H (g 0) (g t))) = c • col P (k t) := by
    rw [hw,hF,show R = LinearMap.toMatrix' (P.R (g 0)) from rfl,LinearMap.toMatrix'_mulVec,map_smul]
    exact congrArg (c • ·) (DFunLike.congr_fun (P.left (g 0)) _)
  simp only [incidence,orbitIncidence,mem_setOf_eq,Function.comp_apply,hv,v,entry_D,entry_R]
  exact ⟨_,ht.1,ht.2.1,ht.2.2,c⁻¹,by rw [hh,inv_smul_smul₀ hc]⟩

theorem bound {k : Vec d → (space P).X} (hk : (space P).M.Plot k)
    (hi : Immersive (B := B) (proj P ∘ k))
    (hp : ∀ᶠ t in 𝓝 0, params P (k t) = params P (k 0))
    (hr : ∀ᶠ t in 𝓝 0, rel P (k 0) (k t) = 1)
    {q : ℤ} (h : ∀ᶠ t in 𝓝 0, k t ∈ incidence P q) {Y : Subvariety B.X}
    (hy : Locus (proj P ∘ k) Y) (Q : SmoothPiece B Y) (x : Q.B.X) :
    (d : ℤ) + (V.pullback Q.regular).monodromyOrbitRank x ≤ sdim Y + q := by
  let g := proj P ∘ k
  have hg : B.M.Plot g := (regular P).preservesPlots hk
  let v := params P (k 0)
  let A := (P.I (g 0)).comp ((frame P (k 0)).mulVecLin.comp (projR P v).mulVecLin)
  apply period_image_bound V hg hi hy A (fixedSpace (projD P v)) (q := q) ?_ Q x
  filter_upwards [h,hp,hr,P.column hg] with t ht hp hr hg
  change k t ∈ orbitIncidence _ _ _ _ _ _ at ht
  simp only [orbitIncidence,mem_setOf_eq,Function.comp_apply,hp] at ht
  obtain ⟨S,hS,hL,hq,c,hc⟩ := ht
  obtain ⟨b,_,hb⟩ := hg
  refine ⟨S,hS,hL,hq,b*c,?_⟩
  have he : (P.F (g 0) (g t)).mulVec (Pi.single P.col 1) = (frame P (k 0)).mulVec (col P (k t)) :=
    col_of_rel P hr
  rw [hb,he,hc,mulVec_smul,map_smul,smul_smul]
  rfl

end
end ZilberPink.Coordinates.HorizontalDimension.FlagSpace

/-! ## Keeping several periods nonconstant on a common incidence leaf -/

namespace ZilberPink.Coordinates.HorizontalDimension.FlagSpace
open Set Filter GradeProjection
open scoped Topology Matrix.Norms.Elementwise
noncomputable section

variable {B : ModelObj} {r d : ℕ} {V : Variation B.M r} (P : FlagEquation B V)
  {I : Type} {s : I → ℕ} (L : ∀ i, Variation B.M (s i))

def test (a : ∀ i, (space P).X → Vec (FlagLine.size (L i).label)) (x : (space P).X) : Prop :=
  ∀ {n : ℕ} (k : Vec n → (space P).X), (space P).M.Plot k → k 0 = x → ∀ i,
    let g := proj P ∘ k
    AnalyticAt ℂ (a i ∘ k) 0 ∧
      ((∀ᶠ t in 𝓝 0, a i (k t) = a i (k 0)) ↔ ∀ᶠ t in 𝓝 0, ∃ c : ℂ,
        FlagLine.generator (L i).label ((L i).H (g 0) (g t)) =
          c • FlagLine.generator (L i).label ((L i).H (g 0) (g 0)))

def eligible (d : ℕ) (q : ℤ) := centers (B := space P) (C := B)
  d (rel P) (params P) (proj P) (test P L) (incidence P q)

theorem local_test [Finite I] (x : (space P).X) :
    ∃ a, (space P).M.Near x (test P L a) := by
  choose a ha using fun i => exists_motion_test (L i) (proj P x)
  refine ⟨fun i => a i ∘ proj P,?_⟩
  let M := (space P).M
  apply (M.eventually_point_iff x (fun z => test P L (fun i => a i ∘ proj P) (M.value z))).mp
  have hh := eventually_all.mpr (fun i =>
    (M.eventually_point_iff x (fun z => ∀ {n : ℕ} (g : Vec n → B.X), B.M.Plot g → g 0 = proj P (M.value z) →
      AnalyticAt ℂ (a i ∘ g) 0 ∧
        ((∀ᶠ t in 𝓝 0, a i (g t) = a i (g 0)) ↔ ∀ᶠ t in 𝓝 0, ∃ c : ℂ,
          FlagLine.generator (L i).label ((L i).H (g 0) (g t)) =
            c • FlagLine.generator (L i).label ((L i).H (g 0) (g 0))))).mpr ((regular P).preimage_near (ha i)))
  exact hh.mono fun y hy n k hk he i => hy i (proj P ∘ k) ((regular P).preservesPlots hk) (congrArg (proj P) he)

theorem center_mem_closure [Finite I] {Z : Subvariety B.X} {g : Vec d → B.X}
    (hg : B.M.Plot g) (hi : Immersive g) (hy : Locus g Z)
    (hpos : ∀ i, sdim Z < d + (L i).data.p Z) (D : Mat (r*r)) {q : ℤ}
    (h : ∀ᶠ t in 𝓝 0, let S := V.H (g 0) (g t)
      S.det ≠ 0 ∧ grade V.weight V.label S ∈ fixedSpace D ∧
        Filtered.rank (parabolicSpace V.label S) (fixedSpace D) ≤ q) :
    g 0 ∈ closure (proj P '' eligible P L d q) := by
  obtain ⟨k,hk,he,hp,hr,hS⟩ := lift_incidence P hg D h
  subst g
  obtain ⟨_,_,_,hF⟩ := pfaffian P
  obtain ⟨a,ha⟩ := local_test P L (k 0)
  have hh (i) := ha.self k hk rfl i
  have hm : ∃ᶠ t in 𝓝 0, ∀ i, fderiv ℂ (a i ∘ k) t ≠ 0 :=
    all_move_frequently (fun i => (hh i).1) (fun i h' =>
      period_line_nonconstant (L i) hg hi hy (hpos i) ((hh i).2.mp h'))
  have hc : ∃ᶠ t in 𝓝 0, k t ∈ eligible P L d q := by
    have hs := hk.eventually_of_near (twice_near ha)
    have := hm.and_eventually (hk.eventually_plot.and ((hi.recenter hg).and
      ((hF.recenter hk hr).and (hS.eventually_nhds.and hs))))
    refine this.mono fun t ⟨ht,hplot,hi,hr,hS,hs⟩ => ?_
    have hb : Tendsto (fun z : Vec d => t+z) (𝓝 0) (𝓝 t) := by
      simpa using (continuous_const_add t).tendsto (0 : Vec d)
    refine ⟨a,hs,fun z => k (t+z),congrArg k (add_zero t),?_,hb.eventually hS⟩
    refine ⟨hplot,hi,by simpa only [add_zero] using hr,
      .of_forall (fun z => (hp _).trans (hp _).symm),fun i => ?_⟩
    change fderiv ℂ (fun z => (a i ∘ k) (t+z)) 0 ≠ 0
    rw [fderiv_comp_add_left,add_zero]
    exact ht i
  apply mem_closure_iff.mpr
  intro O ho hx
  obtain ⟨t,hk,ht⟩ := (hc.and_eventually (hg.eventually_of_near (B.M.near_of_isOpen ho hx))).exists
  exact ⟨_,ht,k t,hk,rfl⟩

end
end ZilberPink.Coordinates.HorizontalDimension.FlagSpace

/-! ## Full-dimensional germs controlled by restricted monodromy -/

namespace ZilberPink.Coordinates.HorizontalDimension

open Set Filter EndHodge GradeProjection
open scoped Topology
noncomputable section

variable {B : ModelObj} {r : ℕ} (V : Variation B.M r) {Z : Subvariety B.X}

private theorem exists_fixed_projection (L : Submodule ℂ (Mat r)) :
    ∃ D : Mat (r*r), D*D = D ∧ fixedSpace D = L := by
  let K := subspace L
  let P := K.subtype.comp K.subtype.leftInverse
  let D := LinearMap.toMatrix' P
  have he (v) : D.mulVec v = P v := LinearMap.toMatrix'_mulVec P v
  have hm (v) : P v ∈ K := (K.subtype.leftInverse v).property
  have hf (v) (hv : v ∈ K) : P v = v :=
    congrArg Subtype.val (LinearMap.leftInverse_apply_of_inj K.ker_subtype ⟨v,hv⟩)
  refine ⟨D, Matrix.ext_iff_mulVec.mpr (fun v => ?_), ?_⟩
  · rw [← Matrix.mulVec_mulVec, he, he, hf _ (hm v)]
  ext X
  rw [mem_fixedSpace, he]
  have ht : pack X ∈ K ↔ X ∈ L := by simp [K]
  exact ⟨fun h => ht.mp (h ▸ hm (pack X)), fun h => hf _ (ht.mpr h)⟩

open private rank_normalized from ZilberPink.PointBounds.Monodromy in
/-- The grading moves inside a single coset of the monodromy Lie algebra.
Adjoining its initial value does not raise the rank modulo a nearby parabolic. -/
theorem near_moving_projector (x : B.X) :
    ∃ D : Mat (r*r), D*D = D ∧ B.M.Near x (fun y =>
      let S := V.H x y
      S.det ≠ 0 ∧ grade V.weight V.label S ∈ fixedSpace D ∧
        Filtered.rank (parabolicSpace V.label S) (fixedSpace D) ≤ V.monodromyOrbitRank x) := by
  let N := lieSpace (V.rational_algebraicMonodromy x)
  let G := fun y => grade V.weight V.label (V.H x y)
  let L := N ⊔ Submodule.span ℂ {G x}
  obtain ⟨D, hD, he⟩ := exists_fixed_projection L
  refine ⟨D, hD, ?_⟩
  rw [he]
  refine ((V.openPatch x x (V.covers x)).and (V.near_path_frame x)).mono ?_
  rintro y ⟨hy, γ, hg, hF⟩
  let F := parabolicSpace V.label (V.H x y)
  have hd := (V.polarized x y hy).basis
  have hdiff : G y - G x ∈ N := by
    simpa only [hg] using (V.transported_moving_loss x γ).1
  have hm : G x ∈ L := Submodule.mem_sup_right (Submodule.subset_span rfl)
  have hm' : G y ∈ L := by
    simpa only [sub_add_cancel] using L.add_mem (Submodule.mem_sup_left hdiff) hm
  have hl : L ≤ N ⊔ F := by
    refine sup_le le_sup_left (Submodule.span_le.mpr (singleton_subset_iff.mpr ?_))
    have ht : G y ∈ F := parabolic_of_commute_grade hd _ rfl
    simpa only [sub_sub_cancel] using
      (N ⊔ F).sub_mem (Submodule.mem_sup_right ht) (Submodule.mem_sup_left hdiff)
  have hr : Filtered.rank F N = V.monodromyOrbitRank x := by
    obtain ⟨_, T, hT, hs⟩ := V.transportedFrame_mem_hodgeDomain B.smooth γ
    have hu := (V.rational_algebraicMonodromy x).groupNormalizer_le
      (V.normalMonodromy_smooth B.smooth x (JoinedIn.target_mem hT).1)
    unfold F
    rw [← hF, parabolicSpace_eq_of_step_eq hs,
      rank_normalized _ _ _ (V.polarized x x (V.covers x)).basis N hu]
    rfl
  refine ⟨hd, hm', (Filtered.rank_mono F hl).trans ?_⟩
  simpa only [hr, Filtered.rank_eq_zero_of_le le_rfl, add_zero] using Filtered.rank_sup_le F N F

/-- Every nonempty relative open contains a full-dimensional immersed germ
with a constant complex projector bounded by the restricted monodromy rank.
This includes zero-period subvarieties. -/
theorem exists_moving_source {U : Set B.X} (hU : IsOpen U) (hne : ((Z : Set B.X) ∩ U).Nonempty) :
    ∃ (g : Vec (Order.height Z).toNat → B.X) (D : Mat (r*r)),
      g 0 ∈ U ∧ B.M.Plot g ∧ Immersive g ∧ Locus g Z ∧ D*D = D ∧
      ∀ᶠ t in 𝓝 0, let S := V.H (g 0) (g t)
        S.det ≠ 0 ∧ grade V.weight V.label S ∈ fixedSpace D ∧
          Filtered.rank (parabolicSpace V.label S) (fixedSpace D) ≤ V.restrictedMonodromyRank Z := by
  let P : Patch B Z := ⟨_, B.M.isOpen_goodCoordinates _ _, B.M.exists_goodCoordinates Z, inter_subset_left⟩
  have hP : ((Z : Set B.X) ∩ (U ∩ P.U)).Nonempty :=
    Z.isIrreducible.2 U P.U hU P.isOpen hne (by rw [inter_comm]; exact P.nonempty)
  obtain ⟨E, hE, he, hg⟩ := B.M.generic_immersedPlot Z
  obtain ⟨x, hx, ⟨hxU, hxP⟩, hxE⟩ :=
    Z.isIrreducible.2 _ _ (hU.inter P.isOpen) hE.isOpen_compl hP (not_subset.mp he)
  obtain ⟨G⟩ := hg x hx hxE
  have hi : Immersive (B := B) G.g := ⟨G.j, G.chart.self_of_nhds, G.immersed⟩
  obtain ⟨Y, hy⟩ := exists_locus (B := B) G.plot
  have hd : sdim Z ≤ sdim Y := B.M.immersion_dim_le (B.M.height_lt_top _) hy.lands G.chart
    (G.plot.analytic_chart G.chart.self_of_nhds) G.immersed
  have hle : Y ≤ Z := hy.minimal _ Z.isClosed G.lands
  have heq := hle.eq_or_lt.resolve_right (fun hlt => (sdim_strictMono (B.M.height_lt_top _) hlt).not_ge hd)
  rw [heq] at hy
  let y : P.piece.B.X := ⟨x, hxP, hx⟩
  obtain ⟨D, hD, j, hj, A, hA, h⟩ := near_moving_projector (V.pullback P.piece.regular) y
  have hn : B.M.Near x (fun z => B.M.rep z j ≠ 0 ∧ B.M.chart j z ∈ A) :=
    ⟨j, hj, A, hA, fun _ h₁ h₂ => ⟨h₁, h₂⟩⟩
  refine ⟨G.g, D, G.center.symm ▸ hxU, G.plot, hi, hy, hD, ?_⟩
  rw [G.center, V.restrictedMonodromyRank_eq P.piece.regular P.piece.image_of_whole y]
  have ht := (B.M.near_of_isOpen P.isOpen hxP).and hn
  filter_upwards [G.lands, G.plot.eventually_of_near (G.center.symm ▸ ht)] with t ht hp
  exact h ⟨G.g t, hp.1, ht⟩ hp.2.1 hp.2.2

end
end ZilberPink.Coordinates.HorizontalDimension

/-! ## Keeping several periods nonconstant on a common incidence leaf -/

namespace ZilberPink.Coordinates.HorizontalDimension
open Set Filter GradeProjection
open scoped Topology Matrix.Norms.Elementwise
noncomputable section

variable {B : ModelObj} {r d : ℕ} {V : Variation B.M r} (P : FlagEquation B V)
  {I : Type} {s : I → ℕ} (L : ∀ i, Variation B.M (s i))

namespace FlagSpace

theorem open_bound_of_dense [Finite I] {U : Set B.X} (ho : IsOpen U) (hne : U.Nonempty) {q : ℤ} (hd : Dense (proj P '' eligible P L d q)) :
    ∃ Z : Subvariety B.X, ((Z : Set B.X) ∩ U).Nonempty ∧ V.data.a Z = V.data.a (whole B.X) ∧ (∀ i, 0 < (L i).data.p Z) ∧
      (d:ℤ) + V.restrictedMonodromyRank Z ≤ sdim Z + q := by
  obtain ⟨_,u,A,hF⟩ := pfaffian P
  obtain ⟨_,⟨a,ha,k,rfl,hk,he⟩,hgood,hv⟩ :=
    generic_moving_open (Test := test P L) V hF (regular_params P) (regular P)
      (fun a {n} b hb ht i => (ht b hb rfl i).1) (incidence_open P) ho hne hd
  let g := proj P ∘ k
  have hg : B.M.Plot g := (regular P).preservesPlots hk.plot
  obtain ⟨Z,hZ⟩ := exists_locus (B := B) hg
  have hr := V.domain_mono (show point (g 0) ≤ Z from singleton_subset_iff.mpr hZ.lands.self_of_nhds)
  rw [V.domain_point] at hr
  let Q := AnchorSpread.piece B Z
  refine ⟨Z,⟨_,hZ.lands.self_of_nhds,hgood⟩,(V.domain_mono (subset_univ _)).antisymm (hv.symm.trans_le hr),fun i => ?_,
    bound P hk.plot hk.immersion hk.parameter hk.horizontal he hZ Q (Classical.arbitrary Q.B.X)⟩
  by_contra! hn
  have hc := period_line_constant (L i) hg hZ hn
  have ht : a i ∘ k =ᶠ[𝓝 0] fun _ => a i (k 0) := (ha.self k hk.plot rfl i).2.mpr hc
  exact hk.active i (ht.fderiv_eq.trans (hasFDerivAt_const (𝕜 := ℂ) _ _).fderiv)

end FlagSpace

theorem weak_patch [Finite I] (V : Variation B.M r) (P : FlagEquation B V)
    (L : ∀ i, Variation B.M (s i)) (α : ℤ) {U : Set B.X} (ho : IsOpen U) (hne : U.Nonempty)
    (hd : Dense (locus {Z | (∀ i, 0 < (L i).data.p Z) ∧ V.restrictedMonodromyRank Z - sdim Z < α})) :
    ∃ Z : Subvariety B.X, ((Z : Set B.X) ∩ U).Nonempty ∧ V.data.a Z = V.data.a (whole B.X) ∧
      (∀ i, 0 < (L i).data.p Z) ∧ V.restrictedMonodromyRank Z - sdim Z < α := by
  let J := Fin ((Order.height (whole B.X)).toNat + 1)
  let q := fun d : J => α + (d.val : ℤ) - 1
  let S := fun d : J => FlagSpace.proj P '' FlagSpace.eligible P L d.val (q d)
  have hs : Dense (⋃ d, S d) := by
    intro w
    refine closure_minimal ?_ isClosed_closure (hd w)
    rintro x hx
    obtain ⟨Y,⟨hp,hr⟩,hy⟩ := mem_iUnion₂.mp hx
    have hdim := (sdim_strictMono B.smooth.1).monotone (le_whole Y)
    let d : J := ⟨(Order.height Y).toNat,Nat.lt_succ_of_le (Int.ofNat_le.mp hdim)⟩
    have hq : V.restrictedMonodromyRank Y ≤ q d := by
      change V.restrictedMonodromyRank Y ≤ α + sdim Y - 1
      omega
    apply closure_mono (subset_iUnion S d)
    by_contra hn
    obtain ⟨g,D,hg,hplot,hi,hY,_,ht⟩ :=
      exists_moving_source V isClosed_closure.isOpen_compl ⟨x,hy,hn⟩
    exact hg (FlagSpace.center_mem_closure P L hplot hi hY (fun i => lt_add_of_pos_right _ (hp i)) D
      (ht.mono fun _ h => ⟨h.1,h.2.1,h.2.2.trans hq⟩))
  obtain ⟨d,hd⟩ := dense_select hs
  obtain ⟨Z,hU,hZ,hp,h⟩ := FlagSpace.open_bound_of_dense P L ho hne hd
  change (d.val:ℤ) + V.restrictedMonodromyRank Z ≤ sdim Z + q d at h
  unfold q at h
  exact ⟨Z,hU,hZ,hp,by omega⟩

end
end ZilberPink.Coordinates.HorizontalDimension

/-! ## Dense families with a bound on restricted monodromy rank minus dimension -/

namespace ZilberPink.Coordinates.HorizontalDimension

open Set
noncomputable section

variable {B : ModelObj} {r : ℕ} {I : Type} [Finite I] {s : I → ℕ}

/-- If the indicated members fill a dense subset of Y, each nonempty
relative open meets a member retaining the generic orbit rank of Y.
The input and the members may be singular. -/
theorem weak_density (V : Variation B.M r) (L : ∀ i, Variation B.M (s i)) (α : ℤ)
    {Y : Subvariety B.X} {U : Set B.X} (ho : IsOpen U) (hne : ((Y : Set B.X) ∩ U).Nonempty)
    (hd : (Y : Set B.X) ⊆ closure (locus {Z | Z ≤ Y ∧ (∀ i, 0 < (L i).data.p Z) ∧
      V.restrictedMonodromyRank Z - sdim Z < α})) :
    ∃ Z : Subvariety B.X, Z ≤ Y ∧ ((Z : Set B.X) ∩ U).Nonempty ∧ V.data.a Z = V.data.a Y ∧
      (∀ i, 0 < (L i).data.p Z) ∧ V.restrictedMonodromyRank Z - sdim Z < α := by
  obtain ⟨Q, ⟨E⟩⟩ := exists_flagEquation V Y
  let P := Q.piece
  let W := V.pullback P.regular
  let K := fun i => (L i).pullback P.regular
  let A := {Z : Subvariety B.X | Z ≤ Y ∧ (∀ i, 0 < (L i).data.p Z) ∧
    V.restrictedMonodromyRank Z - sdim Z < α}
  let D := {T : Subvariety P.B.X | (∀ i, 0 < (K i).data.p T) ∧
    W.restrictedMonodromyRank T - sdim T < α}
  have he (T : Subvariety P.B.X) : T ∈ D ↔ P.regular.imageClosure T ∈ A := by
    have hle : P.regular.imageClosure T ≤ Y := closure_minimal
      (fun _ hx => (P.range_val.subset (image_subset_range _ _ hx)).2) Y.isClosed
    simp only [D, A, mem_setOf_eq, K, W, hle, true_and,
      Variation.pullback_period _ _ B.smooth, Variation.pullback_restrictedMonodromyRank,
      P.regular.sdim_imageClosure_eq_of_injOn T P.embedding.injective.injOn]
  have hs : locus A ⊆ (Y : Set B.X) := by
    intro x hx
    obtain ⟨Z, hZ, hx⟩ := mem_iUnion₂.mp hx
    exact hZ.1 hx
  have hD : Dense (locus D) := by
    refine (OrbitLoss.dense_preimage_piece P hs hd).mono ?_
    intro x hx
    obtain ⟨Z, hZ, hx⟩ := mem_iUnion₂.mp hx
    obtain ⟨T, hT, hx⟩ := OrbitLoss.lift_on_piece P hZ.1 hx
    exact mem_iUnion₂.mpr ⟨T, (he T).mpr (hT.symm ▸ hZ), hx⟩
  have hn : (P.val ⁻¹' U).Nonempty := by
    obtain ⟨y, hy, hy'⟩ := hne
    rw [← P.closure_range] at hy
    obtain ⟨_, hu, x, rfl⟩ := mem_closure_iff.mp hy U ho hy'
    exact ⟨x, hu⟩
  obtain ⟨T, ⟨x, hx, hu⟩, ha, ht⟩ := weak_patch W E K α (ho.preimage P.regular.continuous) hn hD
  obtain ⟨hle, hZ⟩ := (he T).mp ht
  refine ⟨P.regular.imageClosure T, hle, ⟨P.val x, subset_closure (mem_image_of_mem _ hx), hu⟩, ?_, hZ⟩
  rwa [(V.pullback_ranks P.regular B.smooth T).2,
    (V.pullback_ranks P.regular B.smooth _).2, P.image_of_whole] at ha

end
end ZilberPink.Coordinates.HorizontalDimension
