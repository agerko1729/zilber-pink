import ZilberPink.CommonPole.HeckeHeight
import ZilberPink.CompactCounts.Invariants
import ZilberPink.ModularOrbits.Incidence
import ZilberPink.ModularOrbits.Witnesses

/-!
# Height growth and joint Galois orbits

Compare a count with a fixed exponent to the absolute degree of the
Legendre parameter tuple. The archimedean cutoff only needs to hold
on a positive proportion of its conjugates.
-/

namespace ZilberPink.Legendre.HeckeExcess

open Set Coordinates TriangleCusp ConjugateCount
open private finite_legendre from ZilberPink.CompactCounts.Invariants
noncomputable section

variable {k : ℕ} (Y : Subvariety (power k).X)

def GrowthBound (e : ℕ) : Prop :=
  ∀ m : ℕ, ∃ B : ℝ, 1 ≤ B ∧ ∀ H ≥ B, ∀ E : Finset (power k).X,
    (∀ x ∈ E, point x ∈ optima (joint k).V.data.e (inside (Y : Set (power k).X)) ∧
      (∀ i, IsAlgebraic ℚ (parameters x i)) ∧ (∀ i, Real.log (max 1 ‖jInvariant (parameters x i)‖) ≤ H) ∧
      (coordinateDegree (parameters x) : ℝ) ≤ H^m ∧ coordinateHeights (jInvariant ∘ parameters x) (H^m)) →
        (E.card : ℝ) ≤ B*H^e

def GrowthCount : Prop := ∃ e : ℕ, GrowthBound Y e

/-- The invariant heights can grow with a small positive power of
the joint parameter degree. The exponent depends only on the one
in the counting estimate. -/
theorem finite_optimal_of_growth_bound {e : ℕ} (h : GrowthBound Y e) (C : ℝ) :
    {x : (power k).X | point x ∈ optima (joint k).V.data.e (inside (Y : Set (power k).X)) ∧
      coordinateHeights (jInvariant ∘ parameters x)
        (C * (coordinateDegree (parameters x) : ℝ)^(1/((e:ℝ)+1)))}.Finite := by
  classical
  let p := e+1
  let ε := 1/((e:ℝ)+1)
  have hp : 0 < (p:ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
  have hε : 0 < ε := by unfold ε; positivity
  obtain ⟨B,hB,hcount⟩ := h p
  obtain ⟨S,hS⟩ := optimal_parameter_conjugation Y
  obtain ⟨δ,hδ,hpack⟩ := logarithmic_packet S
  let c := max 0 C
  have hc : 0 ≤ c := le_max_left ..
  let A := max B (max c ((k*c+1)/δ))
  have hA : 1 ≤ A := hB.trans (le_max_left ..)
  have hcA : c ≤ A := (le_max_left ..).trans (le_max_right ..)
  let f := fun v : Vec k => jInvariant ∘ v
  have hf (σ : ℂ ≃+* ℂ) (v) : f (σ ∘ v) = σ ∘ f v :=
    funext fun i => (map_jInvariant σ (v i)).symm
  refine (finite_legendre Y (c * (B*A^e/δ))).subset ?_
  rintro x ⟨hx,hh⟩
  let v := parameters x
  let d : ℝ := coordinateDegree v
  have hv (i) : IsAlgebraic ℚ (v i) :=
    ModularDescent.algebraic_preimage (AffineLine.coord_notMem _) (fun σ => σ.fix (hh i).1)
  obtain ⟨K,hK⟩ := exists_coordinateHeights hv
  have hd : 1 ≤ d := Nat.one_le_cast.mpr hK.degree_pos
  let t := d^ε
  have ht : 1 ≤ t := Real.one_le_rpow hd hε.le
  have heq : t^p = d := by
    have h' : ε = 1/(p:ℝ) := by simp [ε,p]
    rw [← Real.rpow_mul_natCast (zero_le_one.trans hd),h',one_div_mul_cancel hp.ne',Real.rpow_one]
  let H := A*t
  have hH : B ≤ H := (le_max_left ..).trans (le_mul_of_one_le_right (by positivity) ht)
  have hD : d ≤ H^p := heq.symm.le.trans (pow_le_pow_left₀ (by positivity)
    (le_mul_of_one_le_left (by positivity) hA) _)
  have hht : c*t ≤ H^p := (mul_le_mul_of_nonneg_right hcA (by positivity)).trans
    (le_self_pow₀ (hB.trans hH) (by unfold p; omega))
  have hlog : ((k:ℝ)*(c*t)+1)/δ ≤ H := calc
    _ ≤ ((k:ℝ)*c+1)*t/δ := by
      rw [add_mul,one_mul,mul_assoc]
      exact div_le_div_of_nonneg_right (add_le_add_right ht _) hδ.le
    _ = ((k:ℝ)*c+1)/δ*t := (div_mul_eq_mul_div ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right ((le_max_right ..).trans (le_max_right ..)) (by positivity)
  have hheight : coordinateHeights (f v) (c*t) :=
    fun i => ⟨(hh i).1,(hh i).2.mono (mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity))⟩
  obtain ⟨F,hF,hu⟩ := hpack f hf v hv (by positivity) hheight
  have hconj (u : F) : ∃ y : (power k).X, parameters y = u.val ∧
      point y ∈ optima (joint k).V.data.e (inside (Y : Set (power k).X)) := by
    obtain ⟨σ,hσ,he⟩ := (hu _ u.property).1
    rw [← he]
    exact hS σ hσ x hx
  choose g hg ho using hconj
  have hi : Function.Injective g := fun u w h => Subtype.ext ((hg u).symm.trans ((congrArg parameters h).trans (hg w)))
  let E := Finset.univ.image g
  have hb : (E.card:ℝ) ≤ B*H^e := by
    apply hcount H hH E
    intro y hy
    obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨⟨σ,_,he⟩,hl⟩ := hu _ u.property
    refine ⟨ho u,?_⟩
    rw [hg u]
    have hj : coordinateHeights (f u.val) (c*t) := by rw [← he,hf]; exact hheight.conjugate σ
    refine ⟨?_,fun i => (hl i).trans hlog,?_,fun i => ⟨(hj i).1,(hj i).2.mono hht⟩⟩
    · rw [← he]
      exact fun i => (hK.conjugate σ i).1
    rw [← he,coordinateDegree_conjugate]
    exact hD
  rw [Finset.card_image_of_injective _ hi,Finset.card_univ,Fintype.card_coe] at hb
  have ht' : t ≤ B*A^e/δ := by
    rw [le_div_iff₀' hδ]
    apply le_of_mul_le_mul_right _ (pow_pos (zero_lt_one.trans_le ht) e)
    rw [mul_assoc,← pow_succ',heq,mul_assoc,← mul_pow]
    exact hF.trans hb
  exact ⟨fun i => ⟨(hheight i).1,(hheight i).2.mono (mul_le_mul_of_nonneg_left ht' hc)⟩,hx⟩

theorem finite_optimal_of_growth_count (h : GrowthCount Y) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ C : ℝ,
      {x : (power k).X | point x ∈ optima (joint k).V.data.e (inside (Y : Set (power k).X)) ∧
        coordinateHeights (jInvariant ∘ parameters x) (C * (coordinateDegree (parameters x) : ℝ)^ε)}.Finite := by
  obtain ⟨e,he⟩ := h
  exact ⟨1/((e:ℝ)+1),by positivity,finite_optimal_of_growth_bound Y he⟩

end
end ZilberPink.Legendre.HeckeExcess

/-!
## Counting optimal Legendre points by arithmetic size and cusp depth

Allow the class representatives and the integer period shifts to vary.
In a single box only the shifts need to agree. The representatives
are selected from a finite set and are fixed locally in the estimate.
-/

namespace ZilberPink.Legendre.HeckeExcess.RelationBox

open Set Filter Coordinates HorizontalDimension TriangleCusp CuspBox IsogenyHeight
open scoped Topology
open private CuspBox.norm_controls from ZilberPink.AndreOort.Counting
noncomputable section
variable {k : ℕ} {Y : Subvariety (power k).X}

private structure Tuple (Y : Subvariety (power k).X) where
  x : (power k).X
  n : Fin k → ℕ
  l : Fin k → Fin k
  z : Vec k
  w : Vec (k*4)
  optimal : point x ∈ optima (joint k).V.data.e (inside (Y : Set (power k).X))
  bounds : ∀ i, (1/2 : ℝ) ≤ (z i).im ∧ Delta.J (z i) + 768 = js i x ∧ ‖z i - shift n i‖ ≤ 3
  small : ‖w‖ ≤ 1
  equation : HeckeEquation l z w
  classes : ∃ S R, GoodClasses x S R l ∧ HeckeSimple S z w

private def put (T : RatioChart (power k) k) (p : Tuple Y) : Data k :=
  pack ((power k).M.chart T.j p.x) p.n p.z p.w

private theorem first_put (T : RatioChart (power k) k) (p : Tuple Y) :
    CuspBox.first p.n (period (put T p)) = p.z := first_pack ..

private theorem norm_put (T : RatioChart (power k) k) (p : Tuple Y)
    (h : ‖(power k).M.chart T.j p.x‖ ≤ 1) : ‖put T p‖ ≤ 3 := by
  have h₁ : (1 : ℝ) ≤ 3 := by norm_num
  refine max_le (max_le (h.trans h₁) (max_le ?_ ((CuspBox.norm_controls p.n).trans h₁))) (p.small.trans h₁)
  exact (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i => (p.bounds i).2.2

private def eligible (m : ℕ) (H : ℝ) (E : Finset (Tuple Y)) :=
  Cuts.Single Tuple.n E ∧ InjOn (Tuple.x (Y := Y)) E ∧ ∀ p ∈ E, BoundedRatios p.w (H^m)

private theorem uniform (Y : Subvariety (power k).X) (m : ℕ) :
    Cuts.PowerBound (eligible (Y := Y) m) (Cuts.cost (k*4)) univ := by
  have hm : ∀ H E D, D ⊆ E → eligible (Y := Y) m H E → eligible m H D := fun _ _ _ hd h =>
    ⟨fun i hi j hj => h.1 i (hd hi) j (hd hj),h.2.1.mono hd,fun i hi => h.2.2 i (hd hi)⟩
  obtain ⟨U,hU,h⟩ := Cuts.PowerBound.of_ultra (l := 𝓟 univ) (e := Cuts.cost (k*4)) hm (by
    intro L _
    obtain ⟨T,hT⟩ := RatioChart.select js (modular_scalar k) (L.map Tuple.x)
    let F := put (Y := Y) T
    let G := L.map F
    have hvalid : ∀ᶠ p in (L : Filter (Tuple Y)), T.valid js p.x ∧ ‖(power k).M.chart T.j p.x‖ ≤ 1 := hT
    have hb : Metric.closedBall (0 : Data k) 3 ∈ G :=
      hvalid.mono fun p hp => mem_closedBall_zero_iff.mpr (norm_put T p hp.2)
    obtain ⟨z,_,hz⟩ := (isCompact_closedBall _ _).ultrafilter_le_nhds G (le_principal_iff.mpr hb)
    have hn (i) : ‖nome (period z) i‖ < 1 := by
      have ha : ContinuousAt (fun s : Data k => ‖nome (period s) i‖) z :=
        (analytic_nome (analytic_period analyticAt_id) i).continuousAt.norm
      have ht : ∀ᶠ p in (L : Filter (Tuple Y)), ‖nome (period (F p)) i‖ ≤ Real.exp (-Real.pi * (1/2)) := by
        refine .of_forall fun p => ?_
        rw [nome_eq (n := p.n) rfl,first_put,Delta.nome_abs,Real.exp_le_exp]
        exact mul_le_mul_of_nonpos_left (p.bounds i).1 (neg_nonpos.mpr Real.pi_pos.le)
      exact (le_of_tendsto (ha.tendsto.comp (show Tendsto F L (𝓝 z) from hz)) ht).trans_lt
        (Real.exp_lt_one_iff.mpr (by linarith only [Real.pi_pos]))
    have hr : ∀ᶠ p in (L : Filter (Tuple Y)), ∃ l, p.l = l := .of_forall fun p => ⟨p.l,rfl⟩
    obtain ⟨l,hl⟩ := Ultrafilter.eventually_exists_iff.mp hr
    obtain ⟨V,hV,b,hb,h⟩ := count_at T Y l hn m
    have he : ∀ᶠ p in (L : Filter (Tuple Y)), T.valid js p.x ∧ F p ∈ sample T Y l ∩ V := by
      filter_upwards [hvalid,hl,show ∀ᶠ p in (L : Filter (Tuple Y)), F p ∈ V from hz hV] with p hp hpl hv
      rw [←hpl]
      refine ⟨hp.1,⟨p.n,p.x,hp.1,p.optimal,rfl,rfl,?_,?_,?_⟩,hv⟩
      · rw [first_put]
        exact fun i => ⟨lt_of_lt_of_le (by norm_num) (p.bounds i).1,(p.bounds i).2.1⟩
      · rw [form_iff (n := p.n) rfl,first_put]
        exact p.equation
      rw [first_put]
      exact p.classes
    refine ⟨_,he,b,hb,fun H hH E hE hP => h H hH F E (fun p hp => (hE p hp).2) ?_ hP.2.2 ?_⟩
    · intro p hp q hq
      exact congrArg (fun n => Fin.append (controls n).1 (controls n).2) (hP.1 p hp q hq)
    exact fun p hp q hq h' => hP.2.1 hp hq
      ((power k).M.eq_of_chart_eq (hE p hp).1.1 (hE q hq).1.1 h'))
  rwa [univ_subset_iff.mp hU] at h

/-- No algebraicity is required. Each period coordinate costs one power
of the archimedean cutoff when summing over integer shifts. -/
theorem index_bound (Y : Subvariety (power k).X) (m : ℕ) :
    ∃ B : ℝ, 2 ≤ B ∧ ∀ H ≥ B, ∀ E : Finset (power k).X,
      (∀ x ∈ E, point x ∈ optima (joint k).V.data.e (inside (Y : Set (power k).X)) ∧
        (∀ i, Real.log (max 1 ‖jInvariant (parameters x i)‖) ≤ H) ∧
        (∀ i, parameters x i ∈ exceptional → (discIndex (parameters x i) : ℝ) ≤ H^m) ∧
        (∀ i j, (matchIndex (parameters x i) (parameters x j) : ℝ) ≤ H^m)) →
      (E.card : ℝ) ≤ B * H^(k + Cuts.cost (k*4)) := by
  classical
  obtain ⟨A,hA,b,hcover⟩ := cover_indices m
  obtain ⟨B,hB,hcount⟩ := uniform Y b
  let C := max A (2^k * B)
  have hC : B ≤ C := (le_mul_of_one_le_left (zero_le_one.trans hB) (one_le_pow₀ (by norm_num))).trans
    (le_max_right ..)
  refine ⟨C,hA.trans (le_max_left ..),fun H hH E hE => ?_⟩
  have h₀ : 0 ≤ H := (zero_le_one.trans hB).trans (hC.trans hH)
  let I := Fin k → Fin ⌊2*H⌋₊
  have hw (x : E) : ∃ (p : Tuple Y) (n : I),
      p.x = x.val ∧ p.n = (fun i => (n i).val) ∧ BoundedRatios p.w (H^b) := by
    obtain ⟨ho,hi,hd,ht⟩ := hE _ x.property
    obtain ⟨S,R,r,hg,hS,hr⟩ := exists_good_classes x.val
    obtain ⟨n,z,w,hz,hw,hv,he,hs⟩ := hcover ((le_max_left ..).trans hH) (parameters x.val)
      (fun _ => AffineLine.coord_notMem _) (fun i h => ⟨hg.2.1 i h,(hS i).mp h⟩) hr hi hd ht
    exact ⟨⟨x.val,fun i => (n i).val,r,z,w,ho,hz,hw,he,S,R,hg,hs⟩,n,rfl,rfl,hv⟩
  choose p n hx hn hw using hw
  have hinj : Function.Injective p := fun x y h => Subtype.ext ((hx x).symm.trans ((congrArg Tuple.x h).trans (hx y)))
  let D (i : I) := Finset.univ.filter (fun x : E => n x = i)
  have hb (i : I) : ((D i).card : ℝ) ≤ B * H^(Cuts.cost (k*4)) := by
    rw [←Finset.card_image_of_injective (D i) hinj]
    apply hcount H (hC.trans hH) _ (fun _ _ => mem_univ _)
    refine ⟨?_,?_,?_⟩
    · rintro _ h₁ _ h₂
      obtain ⟨x,hx',rfl⟩ := Finset.mem_image.mp h₁
      obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp h₂
      rw [hn x,hn y,(Finset.mem_filter.mp hx').2,(Finset.mem_filter.mp hy).2]
    · rintro _ h₁ _ h₂ he
      obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp h₁
      obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp h₂
      exact congrArg p (Subtype.ext ((hx x).symm.trans (he.trans (hx y))))
    rintro _ ht
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp ht
    exact hw x
  have ht := Cuts.card_cover (E := Finset.univ) Finset.univ D
    (fun x _ => ⟨n x,Finset.mem_univ _,Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩⟩) (fun i _ => hb i)
  simp only [Finset.card_univ,Fintype.card_coe] at ht
  have hi : (Fintype.card I : ℝ) ≤ (2*H)^k := by
    rw [show Fintype.card I = ⌊2*H⌋₊^k by simp [I],Nat.cast_pow]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le (by positivity)) _
  calc
    _ ≤ (2*H)^k * (B * H^(Cuts.cost (k*4))) := ht.trans (mul_le_mul_of_nonneg_right hi (by positivity))
    _ = (2^k*B) * H^(k + Cuts.cost (k*4)) := by rw [mul_pow,pow_add]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity)

theorem growth_bound (Y : Subvariety (power k).X) : GrowthBound Y (k + Cuts.cost (k*4)) := by
  intro m
  obtain ⟨b,h⟩ := polynomial_indices_power m
  obtain ⟨B,hB,ht⟩ := index_bound Y b
  refine ⟨B,one_le_two.trans hB,fun H hH E he => ht H hH E ?_⟩
  intro x hx
  obtain ⟨ho,ha,hi,hd,hh⟩ := he x hx
  exact ⟨ho,hi,h (hB.trans hH) (parameters x) (fun _ => AffineLine.coord_notMem _) ha hd hh⟩

theorem growth_count (Y : Subvariety (power k).X) : GrowthCount Y :=
  ⟨_,growth_bound Y⟩

end
end ZilberPink.Legendre.HeckeExcess.RelationBox

/-!
## CM coordinates and finitely many prescribed Hecke orbits

For each positive exponent, the logarithmic heights on this union
are bounded by a constant times that power of the degree.
The bound passes to tuples without requiring independent conjugates.
-/

namespace ZilberPink.Legendre.HeckeExcess

open Set Coordinates TriangleCusp ConjugateCount IncidenceCount
noncomputable section

variable {k : ℕ}

/-- The sources in A are classical modular invariants. -/
def cmHeckeOrbits (A : Finset ℂ) : Set ℂ := Andre.singular ∪ {y | ∃ a ∈ A, relatedJ a y}

private theorem log_bound {d ε : ℝ} (hd : 1 ≤ d) (he : 0 < ε) :
    1 + Real.log d ≤ (1 + ε⁻¹) * d^ε := by
  have hh := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos (zero_lt_one.trans_le hd) ε)
  rw [Real.log_rpow (zero_lt_one.trans_le hd)] at hh
  have h : Real.log d ≤ d^ε/ε := (le_div_iff₀ he).mpr (by linarith only [hh])
  rw [add_mul,one_mul,← div_eq_inv_mul]
  exact add_le_add (Real.one_le_rpow hd he.le) h

theorem cmHeckeOrbits_height {A : Finset ℂ} (hA : ∀ a ∈ A, IsAlgebraic ℚ a)
    {ε : ℝ} (he : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ cmHeckeOrbits A, IsAlgebraic ℚ y ∧
      HeightAtMost (minpoly ℚ y) (C * ((minpoly ℚ y).natDegree : ℝ)^ε) := by
  obtain ⟨B,hB,hb⟩ := CM.singular_height_subpower ε he
  choose D hD hd using fun a : A => fixed_related_log_height (hA a.val a.property)
  obtain ⟨L,hL⟩ := Finite.exists_le (fun a => D a * (1+ε⁻¹))
  refine ⟨max B L,hB.trans (le_max_left ..),fun y hy => ?_⟩
  have hp : 0 ≤ ((minpoly ℚ y).natDegree : ℝ)^ε := by positivity
  rcases hy with hy | ⟨a,ha,hy⟩
  · obtain ⟨hu,hv⟩ := hb y hy
    exact ⟨hu,hv.mono (mul_le_mul_of_nonneg_right (le_max_left ..) hp)⟩
  let s : A := ⟨a,ha⟩
  obtain ⟨hu,hv⟩ := hd s y hy
  have hn : (1:ℝ) ≤ (minpoly ℚ y).natDegree := Nat.one_le_cast.mpr (minpoly.natDegree_pos hu.isIntegral)
  refine ⟨hu,hv.mono ?_⟩
  calc
    _ ≤ D s * ((1+ε⁻¹)*((minpoly ℚ y).natDegree:ℝ)^ε) :=
      mul_le_mul_of_nonneg_left (log_bound hn he) (hD s)
    _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right ((hL s).trans (le_max_right ..)) hp

private theorem coord_degree {v : Vec k} (hv : ∀ i, IsAlgebraic ℚ (v i)) (i : Fin k) :
    (minpoly ℚ (v i)).natDegree ≤ coordinateDegree v := by
  let K := IntermediateField.adjoin ℚ (range v)
  have : FiniteDimensional ℚ K := IntermediateField.finiteDimensional_adjoin (by
    rintro _ ⟨j,rfl⟩
    exact (hv j).isIntegral)
  rw [← IntermediateField.adjoin.finrank (hv i).isIntegral]
  exact IntermediateField.finrank_le_of_le_right
    (IntermediateField.adjoin_simple_le_iff.mpr (IntermediateField.subset_adjoin ℚ _ (mem_range_self i)))

theorem cmHeckeOrbits_tuple {A : Finset ℂ} (hA : ∀ a ∈ A, IsAlgebraic ℚ a) {ε : ℝ} (he : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {k : ℕ} (v : Vec k), (∀ i, v i ∈ cmHeckeOrbits A) →
      coordinateHeights v (C * (coordinateDegree v : ℝ)^ε) := by
  obtain ⟨C,hC,h⟩ := cmHeckeOrbits_height hA he
  refine ⟨C,hC,fun v hv i => ?_⟩
  have ha (j) := (h _ (hv j)).1
  exact ⟨ha i,(h _ (hv i)).2.mono (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (by positivity) (Nat.cast_le.mpr (coord_degree ha i)) he.le) hC)⟩

/-- The degree can be measured on the tuple of invariants itself. -/
theorem finite_optimal_invariant_growth (Y : Subvariety (power k).X) {e : ℕ}
    (h : GrowthBound Y e) (C : ℝ) :
    {x : (power k).X | point x ∈ optima (joint k).V.data.e (inside (Y : Set (power k).X)) ∧
      coordinateHeights (jInvariant ∘ parameters x)
        (C * (coordinateDegree (jInvariant ∘ parameters x) : ℝ)^(1/((e:ℝ)+1)))}.Finite := by
  refine (finite_optimal_of_growth_bound Y h (max 0 C)).subset ?_
  rintro x ⟨hx,hh⟩
  have hv (i) : IsAlgebraic ℚ (parameters x i) :=
    ModularDescent.algebraic_preimage (AffineLine.coord_notMem _) (fun σ => σ.fix (hh i).1)
  have hd := IsogenyHeight.invariant_tuple_degree hv
  exact ⟨hx,fun i => ⟨(hh i).1,(hh i).2.mono (mul_le_mul (le_max_right ..)
    (Real.rpow_le_rpow (by positivity) (Nat.cast_le.mpr hd) (by positivity)) (by positivity) (le_max_left ..))⟩⟩

/-- The counting exponent depends only on the number of slots. -/
theorem finite_optimal_growth (Y : Subvariety (power k).X) (C : ℝ) :
    let e := k + HorizontalDimension.Cuts.cost (k*4)
    {x : (power k).X | point x ∈ optima (joint k).V.data.e (inside (Y : Set (power k).X)) ∧
      coordinateHeights (jInvariant ∘ parameters x)
        (C * (coordinateDegree (jInvariant ∘ parameters x) : ℝ)^(1/((e:ℝ)+1)))}.Finite :=
  finite_optimal_invariant_growth Y (RelationBox.growth_bound Y) C

end
end ZilberPink.Legendre.HeckeExcess
