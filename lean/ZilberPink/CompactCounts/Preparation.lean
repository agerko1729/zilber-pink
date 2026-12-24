import ZilberPink.CompactCounts.Generation
import ZilberPink.MultipleRootBranches
import ZilberPink.RootPatterns
import ZilberPink.WeierstrassRoots

/-!
# Normalizing an analytic equation along a parameter ultrafilter

A finite list of derivatives detects identically vanishing fibers. On
the other fibers divide by the norm of the vector of those derivatives.
Adjoin the normalized vector, translated to have limit zero, as extra
parameters. The equation becomes analytic in the enlarged parameter space.
-/

namespace ZilberPink.Coordinates.Weierstrass
open FiberJets Filter Set
open scoped Topology
noncomputable section
variable {p n d : ℕ} {F : Ultrafilter (Vec p)}

private theorem tendsto_append {a : Vec p → Vec d}
    (hF : (F : Filter (Vec p)) ≤ 𝓝 0) (ha : Tendsto a F (𝓝 0)) :
    Tendsto (fun x => Fin.append x (a x)) F (𝓝 0) := by
  apply tendsto_pi_nhds.mpr
  intro i
  induction i using Fin.addCases with
  | left j => simpa only [Fin.append_left, Pi.zero_apply] using
      ((continuous_apply j).tendsto (0 : Vec p)).mono_left hF
  | right j => simpa only [Fin.append_right, Pi.zero_apply] using tendsto_pi_nhds.mp ha j

private theorem normalized_limit (v : Vec p → Vec d)
    (hn : ∀ᶠ x in (F : Filter _), v x ≠ 0) :
    ∃ b : Vec d, b ≠ 0 ∧ Tendsto (fun x => (‖v x‖ : ℂ)⁻¹ • v x) F (𝓝 b) := by
  let u := fun x => (‖v x‖ : ℂ)⁻¹ • v x
  have hs : Metric.sphere (0 : Vec d) 1 ∈ F.map u := by
    change ∀ᶠ x in (F : Filter _), u x ∈ Metric.sphere 0 1
    filter_upwards [hn] with x hx
    apply mem_sphere_zero_iff_norm.mpr
    simp only [u, norm_smul, norm_inv, Complex.norm_real, norm_norm]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)
  obtain ⟨b,hb,h⟩ := (isCompact_sphere _ _).ultrafilter_le_nhds (F.map u) (le_principal_iff.mpr hs)
  refine ⟨b,fun he => ?_,h⟩
  have hh := mem_sphere_zero_iff_norm.mp hb
  rw [he,norm_zero] at hh
  exact zero_ne_one hh

/-- Either the equation vanishes uniformly near the fiber center, or
its zeros are given by an analytic family whose central fiber is a
nonzero germ. The added parameters depend only on the original parameters.
Both alternatives hold on the product of a filter member and a
neighborhood of the fiber center. -/
theorem normalize_fiber {f : Vec p × Vec n → ℂ} (hf : AnalyticAt ℂ f 0)
    (hF : (F : Filter (Vec p)) ≤ 𝓝 0) :
    (∀ᶠ y in (F : Filter (Vec p)) ×ˢ 𝓝 (0 : Vec n), f y = 0) ∨
    ∃ (d : ℕ) (a : Vec p → Vec d) (g : Vec (p+d) × Vec n → ℂ), Tendsto a F (𝓝 0) ∧
      AnalyticAt ℂ g 0 ∧ (¬ ∀ᶠ t in 𝓝 (0 : Vec n), g (0,t) = 0) ∧
      ∀ᶠ y in (F : Filter (Vec p)) ×ˢ 𝓝 (0 : Vec n),
        (f y = 0 ↔ g (Fin.append y.1 (a y.1), y.2) = 0) := by
  obtain ⟨d,l,B,hB,h⟩ := finite_generation (f := fun _ : Fin 1 => f) (fun _ => hf)
  let v : Vec p → Vec d := fun x i => value f (l i) x
  let L := (F : Filter (Vec p)) ×ˢ 𝓝 (0 : Vec n)
  have hl : L ≤ 𝓝 (0 : Vec p × Vec n) := by
    change L ≤ 𝓝 ((0 : Vec p),(0 : Vec n))
    rw [nhds_prod_eq]
    exact Filter.prod_mono hF le_rfl
  have he : ∀ᶠ y in L, f y = ∑ i, B i y * v y.1 i := (h.filter_mono hl).mono fun _ ht => ht 0
  by_cases hz : ∀ᶠ x in (F : Filter _), v x = 0
  · left
    filter_upwards [he, tendsto_fst.eventually hz] with y hy hz
    simp only [hy,hz,Pi.zero_apply,mul_zero,Finset.sum_const_zero]
  right
  have hn := Ultrafilter.eventually_not.mpr hz
  let c := fun x => (‖v x‖ : ℂ)⁻¹
  let u := fun x => c x • v x
  obtain ⟨b,hb,hu⟩ := normalized_limit v hn
  change Tendsto u F (𝓝 b) at hu
  let a := fun x => u x - b
  have ha : Tendsto a F (𝓝 0) := by simpa only [sub_self] using hu.sub_const b
  let k := fun x => Fin.append x (a x)
  have hk : Tendsto k F (𝓝 0) := tendsto_append hF ha
  let π := fun y : Vec (p+d) × Vec n => (y.1 ∘ Fin.castAdd d,y.2)
  let g := fun y : Vec (p+d) × Vec n => ∑ i, B i (π y) * (y.1 (Fin.natAdd p i) + b i)
  have hf₁ : AnalyticAt ℂ (Prod.fst : Vec (p+d) × Vec n → Vec (p+d)) 0 := analyticAt_fst
  have hπ : AnalyticAt ℂ π 0 :=
    (analyticAt_pi_iff.mpr (fun j => analyticAt_pi_iff.mp hf₁ (Fin.castAdd d j))).prod analyticAt_snd
  have hg : AnalyticAt ℂ g 0 := Finset.analyticAt_fun_sum _ fun i _ =>
    ((hB i).comp_of_eq hπ rfl).mul ((analyticAt_pi_iff.mp hf₁ (Fin.natAdd p i)).add analyticAt_const)
  have hmul : ∀ᶠ y in L, g (k y.1, y.2) = c y.1 * f y := by
    filter_upwards [he] with y hy
    have hp : π (k y.1, y.2) = y := Prod.ext (funext fun _ => Fin.append_left ..) rfl
    rw [hy,Finset.mul_sum]
    unfold g
    rw [hp]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [k, Fin.append_right, a, Pi.sub_apply, sub_add_cancel, u, Pi.smul_apply, smul_eq_mul]
    exact mul_left_comm _ _ _
  have hjet (i) : value g (l i) 0 = b i := by
    have hj : value g (l i) ∘ k =ᶠ[(F : Filter _)] (fun x => u x i) := by
      filter_upwards [slices hmul, (germ_slices hf.eventually_analyticAt).filter_mono hF] with x hx hfx
      have hd : AnalyticAt ℂ (fun s => f (x,s)) 0 :=
        hfx.self_of_nhds.comp (analyticAt_const.prod analyticAt_id)
      exact ((Wronskian.jet_congr (ω := 0) (η := 0) hx (fun _ => .rfl) (l i)).eq_of_nhds).trans
        (Wronskian.jet_const (c x) hd (Wronskian.regular_zero _) (l i)).eq_of_nhds
    have ht := (analytic_value hg (l i)).continuousAt.tendsto.comp hk
    exact tendsto_nhds_unique (ht.congr' hj) (tendsto_pi_nhds.mp hu i)
  refine ⟨d, a, g, ha, hg, ?_, ?_⟩
  · intro hzero
    apply hb
    funext i
    exact (hjet i).symm.trans (value_eq_zero hzero (l i))
  filter_upwards [hmul, tendsto_fst.eventually hn] with y hy hn
  have hc : c y.1 ≠ 0 := inv_ne_zero (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hn))
  change f y = 0 ↔ g (k y.1,y.2) = 0
  simp only [hy,mul_eq_zero,hc,false_or]

end
end ZilberPink.Coordinates.Weierstrass

/-!
## Analytic branches on a projected zero set

An iterated derivative has a simple root at each sampled root.
Keep its order and the number of roots failing at least one test
fixed along the ultrafilter. Bounding that number from above gives
analytic equations on the parameters. Over their zero set the
implicit branch through a sampled root solves every original equation.
-/

namespace ZilberPink.RootElimination

open Set Filter Coordinates ComplexGerms
open scoped Topology
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {x : E} {z : ℂ} {m n : ℕ} {p : E → Polynomial ℂ}
  {I : Type*} {q : I → E → Polynomial ℂ}

/-- Each failing slot of a root enumeration still fails nearby.
If the failure count does not increase, every other slot still
passes all the tests. This also works at a multiple root. -/
private theorem root_continues
    (hp : ∀ᶠ y in 𝓝 x, (p y).Monic ∧ (p y).natDegree = m)
    (hq : ∀ i, ∀ᶠ y in 𝓝 x, (q i y).natDegree ≤ n)
    (hap : ∀ j, AnalyticAt ℂ (fun y => (p y).coeff j) x)
    (haq : ∀ i j, AnalyticAt ℂ (fun y => (q i y).coeff j) x)
    (hz : (p x).eval z = 0) (he : ∀ i, (q i x).eval z = 0) {g : E → ℂ}
    (hu : ∀ᶠ t in 𝓝 (x,z), (∀ i, (q i t.1).eval t.2 = 0) → t.2 = g t.1) :
    ∀ᶠ y in 𝓝 x, badCount (p y) (fun i => q i y) ≤ badCount (p x) (fun i => q i x) →
      (p y).eval (g y) = 0 ∧ ∀ i, (q i y).eval (g y) = 0 := by
  classical
  let S := fun (t : E × Vec m) => Finset.univ.filter fun j => ∃ i, (q i t.1).eval (t.2 j) ≠ 0
  have hcard (t : E × Vec m) (ht : Finset.univ.val.map t.2 = (p t.1).roots) :
      badCount (p t.1) (fun i => q i t.1) = (S t).card := by
    rw [badCount, ← ht, Multiset.countP_map]
    rfl
  apply eventually_of_tuples hp hap
  intro b hb
  have hmem : z ∈ Finset.univ.val.map b := hb.symm ▸ (Polynomial.mem_roots hp.self_of_nhds.1.ne_zero).mpr hz
  obtain ⟨j, _, hj⟩ := Multiset.mem_map.mp hmem
  have hc (k : Fin m) : ContinuousAt (fun t : E × Vec m => (t.1, t.2 k)) (x,b) := by fun_prop
  have hsub : ∀ᶠ t in 𝓝 (x,b), S (x,b) ⊆ S t := by
    apply (eventually_all_finset _).mpr
    intro k hk
    obtain ⟨i,hi⟩ := (Finset.mem_filter.mp hk).2
    have h := ((analytic_eval (hq i) (haq i) (b k)).continuousAt.comp_of_eq (hc k) rfl).eventually_ne hi
    exact h.mono fun _ ht => Finset.mem_filter.mpr ⟨Finset.mem_univ _, i, ht⟩
  have hu' : ∀ᶠ t in 𝓝 (x,b), (∀ i, (q i t.1).eval (t.2 j) = 0) → t.2 j = g t.1 := by
    rw [← hj] at hu
    exact (hc j).eventually hu
  filter_upwards [hsub, hu', continuous_fst.continuousAt.eventually hp] with t ht hu hp htu hn
  have hle : (S t).card ≤ (S (x,b)).card := (hcard t htu).symm.le.trans (hn.trans_eq (hcard (x,b) hb))
  have hs := Finset.eq_of_subset_of_card_le ht hle
  have he' (i) : (q i t.1).eval (t.2 j) = 0 := by
    by_contra h
    have hm : j ∈ S t := Finset.mem_filter.mpr ⟨Finset.mem_univ _, i, h⟩
    obtain ⟨k,hk⟩ := (Finset.mem_filter.mp (hs.symm ▸ hm)).2
    exact hk ((congrArg (q k x).eval hj).trans (he k))
  rw [← hu he']
  exact ⟨(Polynomial.mem_roots hp.1.ne_zero).mp (by rw [← htu]; simp), he'⟩

variable [FiniteDimensional ℂ E]

private theorem branch_of_count
    (hp : ∀ᶠ y in 𝓝 x, (p y).Monic ∧ (p y).natDegree = m)
    (hq : ∀ i, ∀ᶠ y in 𝓝 x, (q i y).natDegree ≤ n)
    (hap : ∀ j, AnalyticAt ℂ (fun y => (p y).coeff j) x)
    (haq : ∀ i j, AnalyticAt ℂ (fun y => (q i y).coeff j) x)
    (hz : (p x).eval z = 0) (he : ∀ i, (q i x).eval z = 0)
    (i : I) (hd : (q i x).derivative.eval z ≠ 0) :
    ∃ g : E → ℂ, AnalyticAt ℂ g x ∧ g x = z ∧
      ∀ᶠ y in 𝓝 x, badCount (p y) (fun j => q j y) ≤ badCount (p x) (fun j => q j x) →
        (p y).eval (g y) = 0 ∧ ∀ j, (q j y).eval (g y) = 0 := by
  have hf : AnalyticAt ℂ (fun t : ℂ × E => (q i t.2).eval t.1) (z,x) :=
    (analytic_eval (hq i) (haq i) z).comp_of_eq (analyticAt_snd.prod analyticAt_fst) rfl
  obtain ⟨g,hg,hg₀,hu⟩ := analytic_simple_root hf (he i) ((q i x).hasDerivAt z) hd
  refine ⟨g,hg,hg₀,root_continues hp hq hap haq hz he ?_⟩
  have ht : Tendsto Prod.swap (𝓝 (x,z)) (𝓝 (z,x)) := continuous_swap.tendsto _
  exact (ht.eventually hu).mono fun _ h h' => h.mp (h' i)

/-- One projected zero set works on a member of the ultrafilter. The branch
may depend on the sampled pair, and only needs to solve the equations
above the local zero set. Only the projection needs to converge. -/
theorem sample_branches [Finite I] {J : Type*} {L : Ultrafilter J} {s : J → E} {b : J → ℂ}
    (hp : ∀ᶠ y in 𝓝 x, (p y).Monic ∧ (p y).natDegree = m)
    (hq : ∀ i, ∀ᶠ y in 𝓝 x, (q i y).natDegree ≤ n)
    (hap : ∀ j, AnalyticAt ℂ (fun y => (p y).coeff j) x)
    (haq : ∀ i j, AnalyticAt ℂ (fun y => (q i y).coeff j) x)
    (ht : Tendsto s L (𝓝 x))
    (hs : ∀ᶠ j in (L : Filter J), (p (s j)).eval (b j) = 0 ∧ ∀ i, (q i (s j)).eval (b j) = 0) :
    ∃ S : Set E, ZerosAt S x ∧ ∀ᶠ j in (L : Filter J), s j ∈ S ∧
      ∃ g : E → ℂ, AnalyticAt ℂ g (s j) ∧ g (s j) = b j ∧
        ∀ᶠ y in 𝓝 (s j), y ∈ S → (p y).eval (g y) = 0 ∧ ∀ i, (q i y).eval (g y) = 0 := by
  obtain ⟨k,hk⟩ := Ultrafilter.eventually_exists_iff.mp
    (((ht.eventually hp).and hs).mono fun _ h => exists_simple_derivative h.1.1 h.1.2 h.2.1)
  let D := fun y => Polynomial.derivative^[k.val] (p y)
  let R := fun (i : Option I) y => i.elim (D y) (fun j => q j y)
  have hR (i) : ∀ᶠ y in 𝓝 x, (R i y).natDegree ≤ max m n := by
    cases i with
    | none =>
        exact hp.mono fun y h => (((Polynomial.natDegree_iterate_derivative (p y) k.val).trans
          (Nat.sub_le _ _)).trans_eq h.2).trans (le_max_left _ _)
    | some i => exact (hq i).mono fun _ h => h.trans (le_max_right _ _)
  have haR (i j) : AnalyticAt ℂ (fun y => (R i y).coeff j) x := by
    cases i with
    | none =>
        change AnalyticAt ℂ (fun y => (Polynomial.derivative^[k.val] (p y)).coeff j) x
        simp_rw [Polynomial.coeff_iterate_derivative, nsmul_eq_mul]
        exact analyticAt_const.fun_mul (hap _)
    | some i => exact haq i j
  let C := fun y => badCount (p y) (fun i => R i y)
  have hb : ∀ᶠ j in (L : Filter J), ∃ l : Fin (m+1), C (s j) = l.val := by
    filter_upwards [ht.eventually hp] with j h
    exact ⟨⟨_, Nat.lt_succ_of_le ((badCount_le _ _).trans_eq h.2)⟩, rfl⟩
  obtain ⟨l,hl⟩ := Ultrafilter.eventually_exists_iff.mp hb
  refine ⟨{y | C y < l.val + 1}, analytic_count_tests hp hR hap haR _, ?_⟩
  have hd := eventually_all.mpr fun i => eventually_eventually_nhds.mpr (hR i)
  have ha := eventually_all.mpr fun i => eventually_analytic_coeff (hR i) (haR i)
  filter_upwards [hs, hk, hl, ht.eventually (eventually_eventually_nhds.mpr hp), ht.eventually hd,
    ht.eventually (eventually_analytic_coeff (hp.mono fun _ h => h.2.le) hap), ht.eventually ha]
      with j hs hk hl hp hR hap haR
  have hz : ∀ i, (R i (s j)).eval (b j) = 0 := by
    rintro (_ | i)
    · exact hk.1
    · exact hs.2 i
  obtain ⟨g,hg,hg₀,h⟩ := branch_of_count hp hR hap haR hs.1 hz none hk.2
  refine ⟨hl.trans_lt (Nat.lt_succ_self _),g,hg,hg₀,?_⟩
  filter_upwards [h] with y hy hc
  obtain ⟨h₁,h₂⟩ := hy ((Nat.le_of_lt_succ hc).trans_eq hl.symm)
  exact ⟨h₁,fun i => h₂ (some i)⟩

end
end ZilberPink.RootElimination

namespace ZilberPink.Coordinates.Weierstrass

open Filter ComplexGerms
open scoped Topology

/-- Branches of a prepared polynomial satisfying all its remainder equations. -/
theorem branch_lift {E I J : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [Fintype J] {m : ℕ} {L : Ultrafilter I} {s : I → E} {z : I → ℂ}
    {c : E → Vec m} {v : J → E → Vec m}
    (hc : AnalyticAt ℂ c 0) (hv : ∀ j, AnalyticAt ℂ (v j) 0) (ht : Tendsto s L (𝓝 0))
    (hs : ∀ᶠ i in (L : Filter I), monic (c (s i)) (z i) = 0 ∧ ∀ j, lower (v j (s i)) (z i) = 0) :
    ∃ S : Set E, ZerosAt S 0 ∧ ∀ᶠ i in (L : Filter I), s i ∈ S ∧
      ∃ g : E → ℂ, AnalyticAt ℂ g (s i) ∧ g (s i) = z i ∧
        ∀ᶠ y in 𝓝 (s i), y ∈ S → monic (c y) (g y) = 0 ∧ ∀ j, lower (v j y) (g y) = 0 := by
  have h := RootElimination.sample_branches (p := fun y => monicPoly (c y))
    (q := fun j y => lowerPoly (v j y)) (b := z)
    (.of_forall fun y => monicPoly_degree (c y)) (fun j => .of_forall fun y => natDegree_lowerPoly_le (v j y))
    (analytic_monicPoly_coeff hc) (fun j => analytic_lowerPoly_coeff (hv j)) ht
  simp only [eval_monicPoly, eval_lowerPoly] at h
  exact h hs

end ZilberPink.Coordinates.Weierstrass
