import ZilberPink.ModularCusp.Triples
import ZilberPink.ModularCusp.FourSlots
import ZilberPink.ModularCusp.PairBounds
import ZilberPink.BKUCases
import ZilberPink.GradingProjectorUniform

/-!
# A common pole with distinct rational offsets in an arbitrary modular power
-/

/-!
## Distinct rational shifts at a common pole

The pairwise condition passes to every selection of distinct
coordinates. It also follows from expansions in a common parameter,
with errors that vanish after multiplication by that parameter.
-/

namespace ZilberPink.Legendre.ModularValuation
open Function Filter Topology Coordinates TriangleCusp DisjointCusp Factors
noncomputable section

def AsymptoticShifts {α I : Type*} (l : Filter α) (f : α → I → ℂ) : Prop :=
  ∃ c : I → ℚ, Injective c ∧ (∀ i,Tendsto (fun p => ‖f p i‖) l atTop) ∧
    ∀ i j,Tendsto (fun p => f p i * (f p j - f p i - (↑(c j - c i) : ℂ))) l (𝓝 0)

namespace AsymptoticShifts
variable {α β I J : Type*} {l : Filter α} {f : α → I → ℂ} {x y : α → ℂ} {c : I → ℚ}

private theorem inverse_zero (hx : Tendsto (fun p => ‖x p‖) l atTop) :
    Tendsto (fun p => (x p)⁻¹) l (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simpa only [norm_inv,comp_def] using tendsto_inv_atTop_zero.comp hx

private theorem difference {a : ℂ} (hx : Tendsto (fun p => ‖x p‖) l atTop)
    (he : Tendsto (fun p => x p * (y p - x p - a)) l (𝓝 0)) :
    Tendsto (fun p => y p - x p) l (𝓝 a) := by
  have ht := ((inverse_zero hx).mul he).add_const a
  rw [zero_mul,zero_add] at ht
  apply ht.congr'
  filter_upwards [hx.eventually (eventually_gt_atTop 0)] with p hp
  rw [←mul_assoc,inv_mul_cancel₀ (norm_pos_iff.mp hp),one_mul,sub_add_cancel]

theorem of_base (hc : Injective c) (hx : Tendsto (fun p => ‖x p‖) l atTop)
    (he : ∀ i,Tendsto (fun p => x p * (f p i - x p - c i)) l (𝓝 0)) :
    AsymptoticShifts l f := by
  have ht i := difference hx (he i)
  refine ⟨c,hc,?_,?_⟩
  · intro i
    refine tendsto_atTop.mpr fun a => ?_
    filter_upwards [hx.eventually (eventually_ge_atTop (a + ‖(c i:ℂ)‖ + 1)),
      (ht i).norm.eventually (gt_mem_nhds (lt_add_one _))] with p hp hq
    have hs := norm_sub_norm_le (x p) (f p i)
    rw [norm_sub_rev] at hs
    linarith
  intro i j
  have h := ((he j).sub (he i)).add
    ((ht i).mul (((ht j).sub (ht i)).sub_const ((c j:ℂ)-(c i:ℂ))))
  simp only [sub_self,mul_zero,add_zero] at h
  apply h.congr'
  exact .of_forall fun p => by simp only [Rat.cast_sub]; ring

theorem restrict (h : AsymptoticShifts l f) {e : J → I} (he : Injective e) :
    AsymptoticShifts l (fun p => f p ∘ e) := by
  obtain ⟨c,hc,hd,ht⟩ := h
  exact ⟨c ∘ e,hc.comp he,fun i => hd (e i),fun i j => ht (e i) (e j)⟩

theorem map (h : AsymptoticShifts l f) {g : β → I → ℂ} {v : α → β}
    (he : ∀ᶠ p in l,f p = g (v p)) : AsymptoticShifts (Filter.map v l) g := by
  obtain ⟨c,hc,hd,ht⟩ := h
  refine ⟨c,hc,fun i => tendsto_map'_iff.mpr ((hd i).congr' ?_),
    fun i j => tendsto_map'_iff.mpr ((ht i j).congr' ?_)⟩ <;>
    filter_upwards [he] with p hp <;> simp only [comp_apply,hp]

theorem ratio (h : AsymptoticShifts l f) (i j : I) :
    Tendsto (fun p => f p j / f p i) l (𝓝 1) := by
  obtain ⟨c,_,hd,ht⟩ := h
  have hh := ((difference (hd i) (ht i j)).mul (inverse_zero (hd i))).add_const 1
  rw [mul_zero,zero_add] at hh
  apply hh.congr'
  filter_upwards [(hd i).eventually (eventually_gt_atTop 0)] with p hp
  have hi := norm_pos_iff.mp hp
  field_simp
  ring
end AsymptoticShifts

variable {d k : ℕ}

def ShiftPole (Y : Subvariety (power d).X) : Prop :=
  ∃ l : Filter (power d).X, l.NeBot ∧ (∀ᶠ p in l,p ∈ (Y : Set (power d).X)) ∧
    AsymptoticShifts l invariant

theorem ShiftPole.unity {Y : Subvariety (power d).X} (h : ShiftPole Y) (i j : Fin d) :
    UnityPole Y i j := by
  obtain ⟨l,hl,hy,hf⟩ := h
  refine ⟨l,1,1,hl,hy,one_pos,one_pos,hf.choose_spec.2.1 i,?_⟩
  simpa only [pow_one] using hf.ratio i j

theorem ShiftPole.project {Y : Subvariety (power d).X} (h : ShiftPole Y) {e : Fin k → Fin d}
    (he : Injective e) : ShiftPole ((projection_regular e).imageClosure Y) := by
  obtain ⟨l,hl,hy,hf⟩ := h
  letI := hl
  refine ⟨Filter.map (projection e) l,inferInstance,
    eventually_map.mpr (hy.mono fun p hp => subset_closure ⟨p,hp,rfl⟩),?_⟩
  apply (hf.restrict he).map
  exact .of_forall fun p => (HeckeExcess.project_invariants e p).symm

end
end ZilberPink.Legendre.ModularValuation

/-!
## Curves with rational shifts in an arbitrary modular power

Every projection of full rank uses distinct slots. Three coordinates
have a power ratio tending to one. Four coordinates inherit the
second-order estimates at the two translated pairs.
-/

namespace ZilberPink.Legendre.ModularValuation

open Set Filter Topology Coordinates TriangleCusp DisjointCusp Factors ModelObj AffineLine
open HeckeExcess.Orbit (jClasses)
noncomputable section

variable {d : ℕ} {Y : Subvariety (power d).X}

theorem ShiftPole.finite_pairs {Z : Subvariety (power 4).X} (h : ShiftPole Z)
    (hd : sdim Z ≤ 1) (hr : (TriangleCusp.joint 4).V.data.a Z = 4) :
    (coincidences Z).Finite := by
  obtain ⟨l,hl,hz,c,hc,hi,ht⟩ := h
  have hn {i j : Fin 4} (hij : i ≠ j) : c i - c j ≠ 0 := sub_ne_zero.mpr (hc.ne hij)
  have he : c 2 - c 0 + (c 3 - c 2) = c 3 - c 0 := by ring
  have hs : ShiftCusp Z (c 1 - c 0) (c 2 - c 0) (c 3 - c 2) := by
    refine ⟨l,hl,hz,hi 0,ht 0 1,ht 0 2,?_⟩
    rw [←Rat.cast_add,he]
    exact ht 0 3
  exact hs.finite_pairs hd hr (CM.TripleCusp.shiftBound (hn (by decide)) (hn (by decide))
    (hn (by decide)) (he.symm ▸ hn (by decide)))

theorem ShiftPole.finite (h : ShiftPole Y) (hd : sdim Y ≤ 1) :
    (optima (TriangleCusp.joint d).V.data.e (inside (Y : Set (power d).X))).Finite := by
  apply finite_curve_of_tests (ordinary_decomposition d) (origin.slot_regular line d) hd
  · intro e C hr
    have hp := h.project (injective_of_full_projection (e:=e) (Y:=Y) hr)
    exact (hp.unity 0 1).finite_triple (((projection_regular e).sdim_imageClosure_le Y).trans hd)
      (by decide)
  intro e C hr
  have hp := h.project (injective_of_full_projection (e:=e) (Y:=Y) hr)
  exact hp.finite_pairs (((projection_regular e).sdim_imageClosure_le Y).trans hd) hr

def JShiftPole (C : Subvariety (target d).X) : Prop :=
  ∃ l : Filter (target d).X, l.NeBot ∧ (∀ᶠ p in l,p ∈ (C : Set (target d).X)) ∧
    AsymptoticShifts l tupleJ

variable {C : Subvariety (target d).X}

/-- Includes curves and points of the source, without a dominance assumption. -/
theorem JShiftPole.finite_over (h : JShiftPole C) (hd : sdim C ≤ 1)
    (hy : (Y : Set (power d).X) ⊆ invariants d ⁻¹' (C : Set (target d).X)) :
    (optima (TriangleCusp.joint d).V.data.e (inside (Y : Set (power d).X))).Finite := by
  classical
  let g := regular_invariants d
  have hY : g.imageClosure Y ≤ C := closure_minimal (image_subset_iff.mpr hy) C.isClosed
  have hd' := g.dimension_of_finite_fiberIn Y (fun x => (finite_invariants d x).subset inter_subset_right)
  by_cases he : g.imageClosure Y = C
  swap
  · have hl := sdim_strictMono (target d).smooth.1 (lt_of_le_of_ne hY he)
    exact finite_of_dim_lt_one (TriangleCusp.joint d).V (by omega)
  rw [he] at hd'
  by_cases hh : Nonempty (Fin d)
  swap
  · exact finite_curve_of_tests (ordinary_decomposition d) (origin.slot_regular line d) (by omega)
      (fun e => (hh ⟨e 0⟩).elim) (fun e => (hh ⟨e 0⟩).elim)
  obtain ⟨i⟩ := hh
  obtain ⟨l,hl,hc,hs⟩ := h
  letI := hl
  have hfin := g.finite_omitted_of_image_dim Y (he.symm ▸ hd)
  rw [he] at hfin
  obtain ⟨K,hK⟩ := (hfin.image (fun x => ‖tupleJ x i‖)).bddAbove
  let f := fun x => if h : x ∈ invariants d '' (Y : Set (power d).X) then h.choose
    else Classical.arbitrary (power d).X
  have hf : ∀ᶠ x in l,f x ∈ (Y : Set (power d).X) ∧ tupleJ x = invariant (f x) := by
    filter_upwards [hc,(hs.choose_spec.2.1 i).eventually (eventually_gt_atTop K)] with x hx hk
    have hm : x ∈ invariants d '' (Y : Set (power d).X) :=
      by_contra fun hn => hk.not_ge (hK ⟨x,⟨hx,hn⟩,rfl⟩)
    rw [show f x = hm.choose from dif_pos hm]
    exact ⟨hm.choose_spec.1,(congrArg tupleJ hm.choose_spec.2.symm).trans (tupleJ_into _)⟩
  have hp : ShiftPole Y := ⟨map f l,inferInstance,eventually_map.mpr (hf.mono fun _ h => h.1),
    hs.map (hf.mono fun _ h => h.2)⟩
  exact hp.finite (by omega)

/-- Neither full rank nor dominance is required for the pullback assertion. -/
theorem JShiftPole.modular (h : JShiftPole C)
    (hd : sdim C ≤ 1) {S : ModelObj} {r : ℕ} {V : Variation S.M r} (U : Fin d → UpperCharts S.M)
    (hr : ∀ x,V.pointOrbitRank x = (classes (fun i => (U i).value x x)).ncard)
    (hc : ∀ x,jValues U x ∈ (C : Set (target d).X)) : Variation.PullbackZilberPink (A:=S) V :=
  V.pullbackZilberPink_iff.mpr (fun _ hA => finite_modular_input U hr hA (fun x _ => hc x)
    (fun x _ => (V.domain_isGreatest (whole S.X)).2 ⟨x,mem_univ _,rfl⟩)
    (fun _ hy _ => h.finite_over hd hy))

end
end ZilberPink.Legendre.ModularValuation

/-!
## Full tuples at a shifted pole

For a fixed positive determinant, a nonzero displacement of
the lifted periods tending to zero forces the height in the
upper half-plane to remain bounded. Distinct shifts rule this
out. Countable avoidance then gives a full tuple.
-/

namespace ZilberPink.Legendre.CM.TripleCusp
open Filter Topology Node TwoPoles RatioLog PoleLimits
open private choose_lift choose_target from ZilberPink.ModularCusp.Periods
noncomputable section

private theorem no_fixed_shift {I : Type} {U : Ultrafilter I} {x y : I → ℂ} {a : ℂ}
    (hx : Tendsto (fun i => ‖x i‖) U atTop) (hy : Tendsto (fun i => ‖y i‖) U atTop)
    (ha : a ≠ 0) (he : Tendsto (fun i => x i*(y i-x i-a)) U (𝓝 0))
    {M : ℕ} (hm : 0 < M) (hr : ∀ᶠ i in (U : Filter I),Correspondence M (x i) (y i)) :
    False := by
  have hn {f : I → ℂ} (h : Tendsto (fun i => ‖f i‖) U atTop) :
      ∀ᶠ i in (U : Filter I),f i ≠ 0 :=
    (h.eventually (eventually_gt_atTop 0)).mono fun _ h => norm_pos_iff.mp h
  have hi {f : I → ℂ} (h : Tendsto (fun i => ‖f i‖) U atTop) :
      Tendsto (fun i => (f i)⁻¹) U (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simpa only [norm_inv,Function.comp_def] using tendsto_inv_atTop_zero.comp h
  obtain ⟨t,ht,ht₀,hj⟩ := rational_cusp
  obtain ⟨w,hw,ew⟩ := choose_lift ht.analytic ht₀ hj (hn hx) (hi hx)
  obtain ⟨p,_,ep⟩ := choose_lift ht.analytic ht₀ hj (hn hy) (hi hy)
  obtain ⟨P,s,_,hP⟩ := choose_target Nat.zero_lt_one 1 ew ep (hr.mono fun _ h => ⟨hm,h⟩)
  have tiny {f : I → ℂ} (h : Tendsto f U (𝓝 0)) : Tiny U (fun _ => 0) f := by
    intro n
    simpa using h.norm.const_mul ((2:ℝ)^n)
  have hh := translate_jet ht.analytic ht₀ (hn hx) (tiny (hi hx))
    (u:=0) (U:=fun _ => 0) (by intro n; simp) (tiny he)
  simp only [add_zero,add_sub_cancel] at hh
  have hlim := (hh.2.1.limit.mul_const κ⁻¹).mul_const (M:ℂ)
  simp only [zero_mul] at hlim
  obtain ⟨i,⟨hl,eh⟩,hne,hs,hw⟩ := (hP.and ((hh.2.2 ha.symm).and
    (((tendsto_zero_iff_norm_tendsto_zero.mp hlim).eventually (gt_mem_nhds zero_lt_one)).and
      (hw.eventually (eventually_gt_atTop ‖(M:ℂ)‖))))).exists
  have eg : cuspTerm t 1 1 (x i) (y i) * κ⁻¹ = delta 1 1 s (w i) (p i) := by
    simp only [Nat.cast_one,div_one,one_mul] at eh
    simp only [delta,Nat.cast_one,div_one,one_mul,eh]
    field_simp [κ_ne]
  rw [eg] at hs
  have hv := hl.pole_ne Nat.zero_lt_one (eg ▸ mul_ne_zero hne (inv_ne_zero κ_ne))
    (by simpa only [Nat.cast_one,mul_one] using hs)
  have hb := (Complex.im_le_norm (w i+offset (P i))).trans (hl.pole_le hv)
  rw [Complex.add_im,offset_im,add_zero] at hb
  exact hw.not_ge hb

end
end ZilberPink.Legendre.CM.TripleCusp

namespace ZilberPink.Legendre.ModularValuation
open Set Filter Topology Coordinates TriangleCusp DisjointCusp Factors
open HeckeExcess.Orbit (jClasses exists_full_tuple_iff)
open private HeckeExcess.Orbit.nondense_classes from ZilberPink.ModularIndices.Generic
noncomputable section

variable {d : ℕ} {C : Subvariety (target d).X}

theorem JShiftPole.full (h : JShiftPole C) :
    ∃ y ∈ (C : Set (target d).X),(jClasses y).ncard = d := by
  obtain ⟨l,hl,hC,c,hc,hp,he⟩ := h
  letI := hl
  apply (exists_full_tuple_iff C).mpr
  constructor
  · intro i b _ hb
    obtain ⟨y,hy,hi⟩ := (hC.and ((hp i).eventually (eventually_gt_atTop ‖b‖))).exists
    rw [hb y hy] at hi
    exact lt_irrefl _ hi
  intro i j hij n hn hr
  have ha : (↑(c j-c i):ℂ) ≠ 0 := by exact_mod_cast sub_ne_zero.mpr (hc.ne hij.symm)
  have hu := Ultrafilter.of_le l
  exact CM.TripleCusp.no_fixed_shift ((hp i).mono_left hu) ((hp j).mono_left hu) ha
    ((he i j).mono_left hu) hn ((hC.mono hr).filter_mono hu)

/-- Only finitely many tuples lose at least two non-CM isogeny classes. -/
theorem JShiftPole.finite_drops (h : JShiftPole C) (hd : sdim C ≤ 1) :
    {y ∈ (C : Set (target d).X) | (jClasses y).ncard + 2 ≤ d}.Finite := by
  have hn := HeckeExcess.Orbit.nondense_classes C h.full fun Y he =>
    Variation.boundsDrops_of_finite (h.finite_over hd (image_subset_iff.mp (he ▸ subset_closure)))
  apply ((target d).M.finite_proper_curve hd isClosed_closure hn.le hn.not_ge).subset
  rintro y ⟨hy,hr⟩
  exact subset_closure ⟨hy,by omega⟩

end
end ZilberPink.Legendre.ModularValuation

/-!
## Analytic conclusions for curves with a prescribed pole

The rank condition is automatic for the system of upper charts.
For any variation satisfying the rank condition we obtain the
finite-union and grading-projector conclusions. A proper period
map at an arithmetic level gives the BKU conclusion.
-/

namespace ZilberPink.Legendre.ModularValuation
open Set Coordinates TriangleCusp DisjointCusp Factors DomainQuotient
noncomputable section
variable {S : ModelObj} {r : ℕ} {V : Variation S.M r}

private theorem analytic_of_modular (h : Variation.PullbackZilberPink (A:=S) V)
    {z : S.X} {Γ : Subgroup (RationalChange r)}
    (hg : V.monodromyGroup z ≤ Γ) (hl : V.DomainLevel S.smooth z Γ) :
    FiniteUnion (V.atypicalBySheaf S.smooth hg hl) := by
  rw [V.atypicalBySheaf_eq,V.atypicalByDimension_eq S.smooth hg hl]
  exact (V.chosen_of_finiteOptima S.smooth hg hl (V.pullbackZilberPink_iff.mp h)).2.1.finiteUnion

private theorem proper_of_modular (D : StalkVariation S.M r) (z : S.X) (Γ : Subgroup (RationalChange r))
    (hg : D.atlas.monodromyGroup z ≤ Γ) (hl : D.atlas.ArithmeticLevel S.smooth z Γ)
    (hp : IsProperMap (D.atlas.hodgePeriodMap hg S.smooth))
    (h : Variation.PullbackZilberPink (A:=S) D.atlas) :
    (maximalMembers (BKU.atypical D.atlas hg)).Finite ∧ ZilberPink.locus (BKU.atypical D.atlas hg) ≠ univ := by
  obtain ⟨hu,hp'⟩ := BKU.of_finiteOptima S D z Γ hg hl hp (D.atlas.pullbackZilberPink_iff.mp h)
  exact ⟨hu.1,hp'⟩

section
variable {d : ℕ} {C : Subvariety (target d).X} (h : JShiftPole C) (hd : sdim C ≤ 1)

include h hd

theorem JShiftPole.system (U : Fin d → UpperCharts S.M)
    (hc : ∀ x,jValues U x ∈ (C : Set (target d).X)) :
    Variation.PullbackZilberPink (A:=S) (Factors.system U).V :=
  h.modular hd U (system_rank U) hc

/-- At a proper arithmetic level the maximal atypical members are finite
and their locus is proper. -/
theorem JShiftPole.proper (D : StalkVariation S.M r) (z : S.X) (Γ : Subgroup (RationalChange r))
    (hg : D.atlas.monodromyGroup z ≤ Γ) (hl : D.atlas.ArithmeticLevel S.smooth z Γ)
    (hp : IsProperMap (D.atlas.hodgePeriodMap hg S.smooth))
    (U : Fin d → UpperCharts S.M)
    (hr : ∀ x,D.atlas.pointOrbitRank x = (classes (fun i => (U i).value x x)).ncard)
    (hc : ∀ x,jValues U x ∈ (C : Set (target d).X)) :
    (maximalMembers (BKU.atypical D.atlas hg)).Finite ∧ ZilberPink.locus (BKU.atypical D.atlas hg) ≠ univ :=
  proper_of_modular D z Γ hg hl hp (h.modular hd U hr hc)

variable (U : Fin d → UpperCharts S.M)
    (hr : ∀ x,V.pointOrbitRank x = (classes (fun i => (U i).value x x)).ncard)
    (hc : ∀ x,jValues U x ∈ (C : Set (target d).X))

include hr hc

theorem JShiftPole.analytic {z : S.X} {Γ : Subgroup (RationalChange r)}
    (hg : V.monodromyGroup z ≤ Γ) (hl : V.DomainLevel S.smooth z Γ) :
    FiniteUnion (V.atypicalBySheaf S.smooth hg hl) :=
  analytic_of_modular (h.modular hd U hr hc) hg hl

theorem JShiftPole.uniform {m : ℕ} (hm : sdim (whole S.X) ≤ m) :
    GradingProjector.Uniform (B:=S) V m :=
  GradingProjector.uniform_of_finite (V.pullbackZilberPink_iff.mp (h.modular hd U hr hc)) hm

end

section
variable {C : Subvariety (target 3).X} (h : JUnityPole C) (hd : sdim C ≤ 1)

include h hd

theorem JUnityPole.system (U : Fin 3 → UpperCharts S.M)
    (hc : ∀ x,jValues U x ∈ (C : Set (target 3).X)) :
    Variation.PullbackZilberPink (A:=S) (Factors.system U).V :=
  h.modular hd U (system_rank U) hc

/-- At a proper arithmetic level the maximal atypical members are finite
and their locus is proper. -/
theorem JUnityPole.proper (D : StalkVariation S.M r) (z : S.X) (Γ : Subgroup (RationalChange r))
    (hg : D.atlas.monodromyGroup z ≤ Γ) (hl : D.atlas.ArithmeticLevel S.smooth z Γ)
    (hp : IsProperMap (D.atlas.hodgePeriodMap hg S.smooth))
    (U : Fin 3 → UpperCharts S.M)
    (hr : ∀ x,D.atlas.pointOrbitRank x = (classes (fun i => (U i).value x x)).ncard)
    (hc : ∀ x,jValues U x ∈ (C : Set (target 3).X)) :
    (maximalMembers (BKU.atypical D.atlas hg)).Finite ∧ ZilberPink.locus (BKU.atypical D.atlas hg) ≠ univ :=
  proper_of_modular D z Γ hg hl hp (h.modular hd U hr hc)

variable (U : Fin 3 → UpperCharts S.M)
    (hr : ∀ x,V.pointOrbitRank x = (classes (fun i => (U i).value x x)).ncard)
    (hc : ∀ x,jValues U x ∈ (C : Set (target 3).X))

include hr hc

theorem JUnityPole.analytic {z : S.X} {Γ : Subgroup (RationalChange r)}
    (hg : V.monodromyGroup z ≤ Γ) (hl : V.DomainLevel S.smooth z Γ) :
    FiniteUnion (V.atypicalBySheaf S.smooth hg hl) :=
  analytic_of_modular (h.modular hd U hr hc) hg hl

theorem JUnityPole.uniform {m : ℕ} (hm : sdim (whole S.X) ≤ m) :
    GradingProjector.Uniform (B:=S) V m :=
  GradingProjector.uniform_of_finite (V.pullbackZilberPink_iff.mp (h.modular hd U hr hc)) hm

end

end
end ZilberPink.Legendre.ModularValuation
