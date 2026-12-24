import ZilberPink.GlobalCounts.Slices
import ZilberPink.ArcResolutionDone
import ZilberPink.LiftBranchRank
import ZilberPink.ConstantRankLeaves
import ZilberPink.CompactCounts.Cuts

/-!
# Immersive parameters at sample points

Choose a holomorphic presentation of minimal source dimension along an
approaching ultrafilter. Vanishing of any nonzero analytic germ would
give a presentation on a smaller coordinate face, so nearby rank maxima
occur along the lifted filter. A common slice of a moving sheet in a
level set would likewise give a smaller presentation. Thus the nearby
fibers are finite at the sampled values, and the differential is injective.

Finally impose the desired vanishing tests on the punctured polydisk.
Resolving their pullbacks cannot increase the source dimension, so
minimality persists. No global compactification is constructed.
-/

namespace ZilberPink.ComplexGerms.Resolution
open Coordinates Filter Set Function Module
open scoped Topology
noncomputable section

variable {n k : ℕ} {F : Ultrafilter (Vec n)} {v : Vec n}

def Minimal (F : Ultrafilter (Vec n)) (v : Vec n) (k : ℕ) : Prop :=
  ∀ {d : ℕ}, Chart d F v → k ≤ d

theorem minimal_exists (hf : (F : Filter _) ≤ 𝓝 v) :
    ∃ (k : ℕ) (_ : Chart k F v), Minimal F v k := by
  classical
  have h : ∃ k, Nonempty (Chart k F v) := by
    obtain ⟨C,_⟩ := exists_chart hf (fun (_ : Fin 0) (_ : Vec n) => (0:ℂ)) (fun _ => analyticAt_const)
    exact ⟨n,⟨C⟩⟩
  obtain ⟨C⟩ := Nat.find_spec h
  exact ⟨_,C,fun D => Nat.find_min' h ⟨D⟩⟩

namespace Minimal
variable (hm : Minimal F v k) (C : Chart k F v)

include hm in
theorem pull {G : Ultrafilter (Vec k)} (he : map C.g (G : Filter _) = F) : Minimal G 0 k := by
  intro d T
  exact hm (T.comp C.g C.analytic C.center he.ge)

include hm in
/-- A minimal presentation cannot be confined to a proper linear subspace. -/
theorem slice (K : Submodule ℂ (Vec k)) (hh : ∀ D ∈ 𝓝 (0 : Vec k),
    ∀ᶠ y in (F : Filter _), ∃ x ∈ D, x ∈ K ∧ C.g x = y) : K = ⊤ := by
  let e := (finBasis ℂ K).equivFun.toContinuousLinearEquiv
  let L : Vec (finrank ℂ K) →L[ℂ] Vec k := K.subtypeL.comp e.symm.toContinuousLinearMap
  have hg : (F : Filter _) ≤ map (C.g ∘ L) (𝓝 0) := by
    intro U hU
    have ht : Tendsto e (𝓝 0) (𝓝 0) := by simpa using e.continuous.tendsto 0
    have hx : ∀ᶠ z : K in 𝓝 0, C.g z.val ∈ U := by
      filter_upwards [ht.eventually (show ∀ᶠ t in 𝓝 0, C.g (L t) ∈ U from hU)] with z h
      simpa [L] using h
    obtain ⟨r,hr,h⟩ := Metric.mem_nhds_iff.mp hx
    filter_upwards [hh _ (Metric.ball_mem_nhds 0 hr)] with y hy
    obtain ⟨x,hx,hK,rfl⟩ := hy
    exact h (a := (⟨x,hK⟩ : K)) hx
  have hdim := hm ⟨C.g ∘ L, C.analytic.comp_of_eq (L.analyticAt 0) L.map_zero,by simp [C.center],hg⟩
  by_contra hn
  have h := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr hn)
  rw [finrank_top,finrank_pi,Fintype.card_fin] at h
  exact h.not_ge hdim

/-- In a minimal source no nonzero analytic germ can vanish along the filter. -/
theorem zero {G : Ultrafilter (Vec k)} (h : Minimal G 0 k) (hG : (G : Filter (Vec k)) ≤ 𝓝 0)
    {f : Vec k → ℂ} (hf : AnalyticAt ℂ f 0) (hz : ∀ᶠ x in (G : Filter _), f x = 0) :
    ∀ᶠ x in 𝓝 0, f x = 0 := by
  by_contra hn
  obtain ⟨E,a,ha⟩ := resolves k G hG f hf (not_eventually.mp hn)
  obtain ⟨L,hL,he⟩ := lift_ultra E.lifts
  have ht : ∀ᶠ z in (L : Filter (Vec k)), ∃ i, z i = 0 := by
    filter_upwards [ha.near_ne.filter_mono hL,(show Tendsto E.g L G from he.le).eventually hz] with z h hz
    by_contra! H
    exact (h.mpr (fun i _ => H i)) hz
  obtain ⟨i,hi⟩ := Ultrafilter.eventually_exists_iff.mp ht
  let P : Vec k →ₗ[ℂ] ℂ := LinearMap.proj i
  have heq : P.ker = ⊤ := h.slice E P.ker (by
    intro D hD
    apply he.ge
    change ∀ᶠ z in (L : Filter (Vec k)), ∃ x ∈ D, x ∈ P.ker ∧ E.g x = E.g z
    filter_upwards [hL hD,hi] with z hz hi
    exact ⟨z,hz,hi,rfl⟩)
  have hf : (fun _ => (1 : ℂ)) ∈ P.ker := by rw [heq]; exact Submodule.mem_top
  exact one_ne_zero hf

theorem zeros {G : Ultrafilter (Vec k)} (h : Minimal G 0 k) (hG : (G : Filter (Vec k)) ≤ 𝓝 0)
    {Z : Set (Vec k)} (hz : ZerosAt Z 0) (hs : Z ∈ G) : Z ∈ 𝓝 0 := by
  obtain ⟨B,hB,he⟩ := hz
  have hc (b : B) : ∀ᶠ y in 𝓝 0, b.val y = 0 := h.zero hG (hB _ b.property)
    (((he.filter_mono hG).and hs).mono fun _ h => h.1.mp h.2 _ b.property)
  filter_upwards [he,eventually_all.mpr hc] with x he hc
  exact he.mpr (fun f hf => hc ⟨f,hf⟩)

open LocalBranch in
include hm in
theorem maximum {G : Ultrafilter (Vec k)} (hG : (G : Filter (Vec k)) ≤ 𝓝 0)
    (he : map C.g (G : Filter _) = F) :
    ∀ᶠ x in (G : Filter (Vec k)), ∀ᶠ y in 𝓝 x, derivativeRank C.g y ≤ derivativeRank C.g x := by
  have hh : ∀ᶠ x in (G : Filter (Vec k)), ∃ r : Fin (n+1), derivativeRank C.g x = r.val := by
    refine .of_forall fun x => ⟨⟨_,Nat.lt_succ_of_le ?_⟩,rfl⟩
    simpa [derivativeRank] using (fderiv ℂ C.g x).toLinearMap.range.finrank_le
  obtain ⟨r,hr⟩ := Ultrafilter.eventually_exists_iff.mp hh
  have hz : ∀ᶠ y in 𝓝 0, derivativeRank C.g y < r.val + 1 := zeros (hm.pull C he) hG
    (zerosAt_rank_lt C.analytic (r.val+1)) (hr.mono fun _ h => Nat.lt_succ_of_le h.le)
  filter_upwards [hr, hz.eventually_nhds.filter_mono hG] with x hx hz
  rw [hx]
  exact hz.mono fun _ h => Nat.le_of_lt_succ h

/-- At a local rank maximum, an isolated point of the fiber has
injective differential. -/
theorem injective_of_isolated {f : Vec k → Vec n} {x : Vec k}
    (hf : AnalyticAt ℂ f x)
    (hr : ∀ᶠ y in 𝓝 x, LocalBranch.derivativeRank f y ≤ LocalBranch.derivativeRank f x)
    (hi : ∀ᶠ y in 𝓝 x, f y = f x → y = x) : Injective (fderiv ℂ f x) := by
  let V := (fderiv ℂ f x).toLinearMap.ker
  obtain ⟨P,K,L,H,_,hL,hleft,hright,_,hH,_⟩ := ConstantRank.product_chart hf hr
  let a := K x
  let b (w : V) := (P (f x),w)
  have h₀ : L (b a) = x := hleft.self_of_nhds
  have hb : Tendsto b (𝓝 a) (𝓝 (b a)) := (continuous_const.prodMk continuous_id).tendsto a
  have ht : Tendsto (L ∘ b) (𝓝 a) (𝓝 x) := by
    have hh : Tendsto (L ∘ b) (𝓝 a) (𝓝 (L (b a))) := hL.continuousAt.tendsto.comp hb
    rwa [h₀] at hh
  have he : (id : V → V) =ᶠ[𝓝 a] (fun _ => a) := by
    filter_upwards [ht.eventually hi, ht.eventually hH, hb.eventually hright] with y hi hH' he
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj he
    have hv : f (L (b y)) = f x := hH'.symm.trans ((congrArg H h₁).trans hH.self_of_nhds)
    exact h₂.symm.trans (congrArg K (hi hv))
  have hd := he.fderiv_eq (𝕜 := ℂ)
  rw [fderiv_id,fderiv_const_apply] at hd
  apply LinearMap.ker_eq_bot.mp
  apply bot_unique
  intro z hz
  exact congrArg Subtype.val (DFunLike.congr_fun hd (⟨z,hz⟩ : V))

end Minimal
end
end ZilberPink.ComplexGerms.Resolution

/-! ## A minimal holomorphic parametrization is immersive at the lifted samples -/

namespace ZilberPink.ComplexGerms.Resolution.Minimal
open Coordinates HorizontalDimension.Cuts Filter Set Function Module
open scoped Topology
noncomputable section
variable {n k : ℕ} {F : Ultrafilter (Vec n)} {v : Vec n}
  (hm : Minimal F v k) (C : Chart k F v)

include hm in
/-- A common slice in a positive-dimensional sheet of a level set
would lower the dimension of the presentation. -/
private theorem local_bound (G : Ultrafilter (Vec k)) (hG : (G : Filter (Vec k)) ≤ 𝓝 0)
    (he : map C.g (G : Filter _) = F) :
    ∃ D ∈ G, PowerBound (fun _ E => Single C.g E) 0 D := by
  classical
  let a := fun x => C.g x - v
  have ha : Tendsto a G (𝓝 0) := by simpa only [sub_self] using (C.lim.mono_left hG).sub_const v
  let S := {z : Vec n × Vec k | C.g z.2 - v = z.1}
  have hS : ZerosAt S 0 := by
    let B := fun (z : Vec n × Vec k) => C.g z.2 - v - z.1
    have hB : AnalyticAt ℂ B 0 := ((C.analytic.comp_of_eq analyticAt_snd rfl).sub analyticAt_const).sub analyticAt_fst
    refine ⟨Finset.univ.image (fun i z => B z i),?_,?_⟩
    · rintro _ h
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
      exact analyticAt_pi_iff.mp hB i
    exact .of_forall fun z => by
      simp only [Finset.forall_mem_image,Finset.mem_univ,true_implies]
      exact sub_eq_zero.symm.trans funext_iff
  have hx : Tendsto (id : Vec k → Vec k) G (𝓝 0) := tendsto_id.mono_left hG
  obtain ⟨T⟩ := Weierstrass.hasSheets k G a id ha hx hS (.of_forall fun _ => rfl)
  have hpath : ∀ᶠ i in (G : Filter (Vec k)), ∀ᶠ u in 𝓝 (T.free i), C.g (T.path i u) = C.g i :=
    T.lift.mono fun _ h => h.2.2.mono fun _ ht => sub_left_inj.mp ht.2
  have htop : T.free.ker = ⊤ := hm.slice C _ (by
    intro D hD
    apply he.ge
    exact T.analytic_slice hx C.analytic hpath hD)
  have hf z : T.free z = 0 := by
    change z ∈ T.free.ker
    rw [htop]
    exact Submodule.mem_top
  have hstat : ∀ᶠ i in (G : Filter (Vec k)), ∀ᶠ u in 𝓝 (T.free i), T.path i u = i := by
    filter_upwards [T.lift] with i hi
    filter_upwards [hi.2.2] with z hz
    have he : z = T.free i := hz.1.symm.trans ((hf _).trans (hf _).symm)
    rw [he]; exact hi.2.1
  obtain ⟨U,hU,M,hM⟩ := T.vertical_bound hx analyticAt_id hstat
  refine ⟨U,hU,max 1 M,le_max_left ..,fun _ _ E hE he => ?_⟩
  have hv := hM E hE (fun i hi j hj => congrArg (· - v) (he i hi j hj)) injective_id.injOn
  simpa only [pow_zero,mul_one] using (Nat.cast_le.mpr hv : (E.card:ℝ) ≤ M).trans (le_max_right 1 (M:ℝ))

include hm in
/-- Combining the local bounds for all lifts handles the whole nearby fiber. -/
private theorem finite_fibers : ∃ U ∈ 𝓝 (0 : Vec k),
    ∀ᶠ y in (F : Filter (Vec n)), {z ∈ U | C.g z = y}.Finite := by
  classical
  let l := 𝓝 (0 : Vec k) ⊓ comap C.g (F : Filter _)
  have hf (G : Ultrafilter (Vec k)) (hl : (G : Filter _) ≤ l) :
      ∃ D ∈ G, PowerBound (fun _ E => Single C.g E) 0 D := by
    have he : G.map C.g = F := Ultrafilter.eq_of_le (map_le_iff_le_comap.mpr (hl.trans inf_le_right))
    exact local_bound hm C G (hl.trans inf_le_left) (congrArg (fun G : Ultrafilter (Vec n) => (G : Filter (Vec n))) he)
  obtain ⟨D,hD,B,_,hb⟩ := PowerBound.of_ultra (fun _ _ _ h he => Single.mono he h) hf
  obtain ⟨U,hU,P,hP,hsub⟩ := mem_inf_iff.mp hD
  obtain ⟨V,hV,hp⟩ := mem_comap.mp hP
  refine ⟨U,hU,?_⟩
  filter_upwards [hV] with y hy
  by_contra h
  obtain ⟨E,hE,he⟩ := Set.Infinite.exists_subset_card_eq h (⌊B⌋₊+1)
  have hc : ∀ i ∈ E, i ∈ D := by
    intro i hi
    obtain ⟨hu,he⟩ := hE hi
    rw [hsub]
    exact ⟨hu,hp (show C.g i ∈ V by rwa [he])⟩
  have hs := hb B le_rfl E hc (fun i hi j hj => (hE hi).2.trans (hE hj).2.symm)
  simp only [he,pow_zero,mul_one,Nat.cast_add,Nat.cast_one] at hs
  exact (Nat.lt_floor_add_one B).not_ge hs

include hm in
theorem immersive {G : Ultrafilter (Vec k)} (hG : (G : Filter (Vec k)) ≤ 𝓝 0)
    (he : map C.g (G : Filter _) = F) : ∀ᶠ x in (G : Filter _), Injective (fderiv ℂ C.g x) := by
  obtain ⟨U,hU,hf⟩ := finite_fibers hm C
  filter_upwards [hG C.analytic.eventually_analyticAt,hm.maximum C hG he,
    (show Tendsto C.g G F from he.le).eventually hf,
    (show ∀ᶠ x in 𝓝 (0 : Vec k), x ∈ U from hU).eventually_nhds.filter_mono hG]
    with x hx hr hf hu
  apply injective_of_isolated hx hr
  let S := {z ∈ U | C.g z = C.g x} \ {x}
  have hS : S.Finite := Set.Finite.subset hf (fun _ h => h.1)
  have hn : ∀ᶠ y in 𝓝 x, y ∉ S := hS.isClosed.isOpen_compl.mem_nhds (by simp [S])
  filter_upwards [hn,hu] with y hn hy he
  exact by_contra fun h => hn ⟨⟨hy,he⟩,h⟩

end
end ZilberPink.ComplexGerms.Resolution.Minimal

/-! ## Punctured tests with immersion at the lifted samples -/

namespace ZilberPink.Coordinates.ArcResolution
open Filter Set Function ComplexGerms
open scoped Topology
noncomputable section
variable {n : ℕ} {x : Vec n} {F : Ultrafilter (Vec n)}

/-- Resolve the pullbacks of the equations to a source of minimal
dimension. The dimension cannot increase during resolution. -/
private theorem minimal_tests (hF : (F : Filter _) ≤ 𝓝 x)
    (A : Finset (Set (Vec n))) (ha : ∀ S ∈ A, ZerosAt S x) :
    ∃ (k : ℕ) (g : Vec k → Vec n), Resolution.Minimal F x k ∧
      AnalyticAt ℂ g 0 ∧ g 0 = x ∧ (F : Filter _) ≤ map g (𝓝[torus k] 0) ∧
      ∀ᶠ u in 𝓝[torus k] 0, ∀ T ∈ A, (g u ∈ T ↔ T ∈ F) := by
  classical
  obtain ⟨j,C,hmin⟩ := Resolution.minimal_exists hF
  obtain ⟨H,hH,heq⟩ := Resolution.lift_ultra C.lifts
  let I := ↥A
  choose Q hQ he using fun i : I => ha i.val i.property
  let R := Finset.univ.biUnion Q
  let b (f : Vec n → ℂ) := f ∘ C.g
  obtain ⟨k,e,hk,he',he₀,hlift,hh⟩ := resolves hH (R.image b) (by
    intro f hf
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hf
    obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hu
    exact (hQ i u hi).comp_of_eq C.analytic C.center)
  let g := C.g ∘ e
  have hg : AnalyticAt ℂ g 0 := C.analytic.comp_of_eq he' he₀
  have h₀ : g 0 = x := (congrArg C.g he₀).trans C.center
  have hm : (F : Filter _) ≤ map g (𝓝[torus k] 0) := by
    unfold g
    rw [← map_map]
    exact heq.ge.trans (map_mono hlift)
  let l := 𝓝[torus k] (0:Vec k)
  have hg' : Tendsto g l (𝓝 x) := h₀ ▸ hg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hd (f : R) : ∀ᶠ u in l, f.val (g u) = 0 ↔ ∀ᶠ y in (F : Filter _), f.val y = 0 := by
    rcases hh _ (Finset.mem_image_of_mem b f.property) with h|h
    · have ht : ∀ᶠ u in l, f.val (g u) = 0 := h.filter_mono nhdsWithin_le_nhds
      exact ht.mono fun _ hx => iff_of_true hx (hm ht)
    have ht : ∀ᶠ u in l, f.val (g u) ≠ 0 := eventually_nhdsWithin_iff.mpr h
    have hn : ¬ ∀ᶠ y in (F : Filter _), f.val y = 0 := Ultrafilter.eventually_not.mp (hm ht)
    exact ht.mono fun _ hx => iff_of_false hx hn
  refine ⟨k,g,fun D => hk.trans (hmin D),hg,h₀,hm,?_⟩
  filter_upwards [eventually_all.mpr hd,hg'.eventually (eventually_all.mpr he)] with u hd hu T hT
  let i : I := ⟨T,hT⟩
  have he' := (he i).filter_mono hF
  have ht (f : Q i) : f.val (g u) = 0 ↔ ∀ᶠ y in (F : Filter _), f.val y = 0 :=
    hd ⟨f,Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,f.property⟩⟩
  constructor
  · intro h
    have hf := eventually_all.mpr (fun f : Q i => (ht f).mp ((hu i).mp h _ f.property))
    exact (he'.and hf).mono fun _ h => h.1.mpr (fun f hf => h.2 ⟨f,hf⟩)
  intro h
  exact (hu i).mpr fun f hf => (ht ⟨f,hf⟩).mpr ((he'.and h).mono fun _ h => h.1.mp h.2 f hf)

private theorem minimal_unit (hF : (F : Filter _) ≤ 𝓝 x)
    (A : Finset (Set (Vec n))) (ha : ∀ S ∈ A, ZerosAt S x) :
    ∃ (k : ℕ) (g : Vec k → Vec n), Resolution.Minimal F x k ∧ AnalyticOnNhd ℂ g (Metric.ball 0 1) ∧ g 0 = x ∧
      (F : Filter _) ≤ Filter.map g (𝓝[torus k] 0) ∧
      ∀ u ∈ Metric.ball 0 1, u ∈ torus k → ∀ T ∈ A, (g u ∈ T ↔ T ∈ F) := by
  obtain ⟨k,g,hmin,hg,h₀,hm,he⟩ := minimal_tests hF A ha
  obtain ⟨r,hr,hu⟩ := Metric.mem_nhds_iff.mp (hg.eventually_analyticAt.and (eventually_nhdsWithin_iff.mp he))
  let a := (r : ℂ)
  have ha' : a ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  let p := fun t : Vec k => a • t
  let q := fun t : Vec k => a⁻¹ • t
  have hp (t : Vec k) (ht : t ∈ Metric.ball 0 1) : p t ∈ Metric.ball 0 r := by
    rw [mem_ball_zero_iff,show p t = (r:ℂ) • t from rfl,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr]
    simpa using mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp ht) hr
  have hq : Tendsto q (𝓝[torus k] 0) (𝓝[torus k] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,(eventually_mem_nhdsWithin).mono fun u hu i => mul_ne_zero (inv_ne_zero ha') (hu i)⟩
    have he' : q 0 = 0 := smul_zero _
    have hq' : Tendsto q (𝓝[torus k] 0) (𝓝 (q 0)) :=
      ((show Continuous q by fun_prop).tendsto 0).mono_left nhdsWithin_le_nhds
    rwa [he'] at hq'
  have han (t) : AnalyticAt ℂ p t := analyticAt_pi_iff.mpr fun i =>
    analyticAt_const.mul (analyticAt_pi_iff.mp analyticAt_id i)
  refine ⟨k,g ∘ p,hmin,fun t ht => (hu (hp t ht)).1.comp (han t),
    by simp [p,h₀],hm.trans ?_,fun t ht hn => (hu (hp t ht)).2 (fun i => mul_ne_zero ha' (hn i))⟩
  intro U hU
  change ∀ᶠ t in 𝓝[torus k] 0, g t ∈ U
  filter_upwards [hq.eventually (show ∀ᶠ t in 𝓝[torus k] 0, g (p t) ∈ U from hU)] with t ht
  simpa [p,q,ha'] using ht

/-- Immersion is guaranteed along the lifted samples, even though
the parametrization can degenerate on the boundary. -/
theorem immersive_unit (hF : (F : Filter _) ≤ 𝓝 x)
    (A : Finset (Set (Vec n))) (ha : ∀ S ∈ A, ZerosAt S x) :
    ∃ (k : ℕ) (g : Vec k → Vec n), AnalyticOnNhd ℂ g (Metric.ball 0 1) ∧ g 0 = x ∧
      (F : Filter _) ≤ Filter.map g (𝓝[torus k] 0) ∧
      (∀ u ∈ Metric.ball 0 1, u ∈ torus k → ∀ T ∈ A, (g u ∈ T ↔ T ∈ F)) ∧
      ∃ G : Ultrafilter (Vec k), (G : Filter _) ≤ 𝓝[torus k] 0 ∧ map g (G : Filter _) = F ∧
        ∀ᶠ u in (G : Filter _), Injective (fderiv ℂ g u) := by
  obtain ⟨k,g,hm,hg,h₀,hl,ht⟩ := minimal_unit hF A ha
  obtain ⟨G,hG,he⟩ := Resolution.lift_ultra hl
  let C : Resolution.Chart k F x :=
    ⟨g,hg 0 (Metric.mem_ball_self zero_lt_one),h₀,hl.trans (map_mono nhdsWithin_le_nhds)⟩
  exact ⟨k,g,hg,h₀,hl,ht,G,hG,he,hm.immersive C (hG.trans nhdsWithin_le_nhds) he⟩

end
end ZilberPink.Coordinates.ArcResolution
