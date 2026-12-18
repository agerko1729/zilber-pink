import ZilberPink.MultipleRootBranches
import ZilberPink.RootPatterns

/-!
# Generic holomorphic products over selected roots

A finite list of polynomial tests selects distinct roots by
their pattern of vanishing. Generically that pattern and the
zeros of the iterated derivatives persist on nearby enumerations
with multiplicity. The implicit branches of these derivatives
then parametrize the selected roots without repetitions.
-/

namespace ZilberPink.RootElimination

open Filter Coordinates ComplexGerms
open scoped Topology

noncomputable section

variable {I : Type*}

/-- Select distinct roots by the indices of the equations they satisfy. -/
def rootSet (Q : Set I → Prop) (p : Polynomial ℂ) (q : I → Polynomial ℂ) : Finset ℂ := by
  classical
  exact p.roots.toFinset.filter fun z => Q {i | (q i).eval z = 0}

theorem mem_rootSet {Q : Set I → Prop} {p : Polynomial ℂ} {q : I → Polynomial ℂ} {z : ℂ}
    (hp : p ≠ 0) :
    z ∈ rootSet Q p q ↔ p.eval z = 0 ∧ Q {i | (q i).eval z = 0} := by
  simp only [rootSet, Finset.mem_filter, Multiset.mem_toFinset, Polynomial.mem_roots hp, Polynomial.IsRoot]

private theorem mem_rootSet_tuple {Q : Set I → Prop} {p : Polynomial ℂ} {q : I → Polynomial ℂ}
    {m : ℕ} {b : Vec m} (hb : Finset.univ.val.map b = p.roots) {z : ℂ} :
    z ∈ rootSet Q p q ↔ (∃ j, b j = z) ∧ Q {i | (q i).eval z = 0} := by
  simp only [rootSet, Finset.mem_filter, Multiset.mem_toFinset, ← hb, Multiset.mem_map,
    Finset.mem_univ_val, true_and]

variable [Finite I] {d m n : ℕ} {x : Vec d}
    {p : Vec d → Polynomial ℂ} {q : I → Vec d → Polynomial ℂ}
    (hp : ∀ᶠ y in 𝓝 x, (p y).Monic ∧ (p y).natDegree = m)
    (hq : ∀ i, ∀ᶠ y in 𝓝 x, (q i y).natDegree ≤ n)
    (hap : ∀ j, AnalyticAt ℂ (fun y => (p y).coeff j) x)
    (haq : ∀ i j, AnalyticAt ℂ (fun y => (q i y).coeff j) x) (Q : Set I → Prop)

include hp hq hap haq

/-- Near a generic parameter the selected roots are exactly
the values of distinct holomorphic branches. -/
theorem generic_branches :
    let L := fun y => rootSet Q (p y) (fun i => q i y)
    ∀ᶠ y in generic x, ∃ g : ↥(L y) → Vec d → ℂ,
      (∀ z, AnalyticAt ℂ (g z) y ∧ g z y = z.val) ∧
      ∀ᶠ t in 𝓝 y, Function.Injective (fun z => g z t) ∧ L t = Finset.univ.image (fun z => g z t) := by
  classical
  intro L
  have hq' := eventually_all.mpr fun i => generic_pattern hp (hq i) hap (haq i)
  have hd' := eventually_all.mpr fun k : Fin m =>
    generic_pattern hp (derivative_bound hp k.val) hap (analytic_derivative_coeff hap k.val)
  have hp' := eventually_analytic_coeff (hp.mono fun _ h => h.2.le) hap
  filter_upwards [hq', hd', hp'.filter_mono generic_le_nhds,
    (eventually_eventually_nhds.mpr hp).filter_mono generic_le_nhds] with y hqy hdy hay hpy
  choose g k hga hg₀ hder hg using fun z : ↥(L y) =>
    multiple_branch hpy hay ((mem_rootSet hpy.self_of_nhds.1.ne_zero).mp z.property).1
  refine ⟨g, fun z => ⟨hga z, hg₀ z⟩, ?_⟩
  have hinj : ∀ᶠ t in 𝓝 y, Function.Injective (fun z => g z t) := by
    apply eventually_all.mpr
    intro z
    apply eventually_all.mpr
    intro w
    by_cases he : z = w
    · exact Eventually.of_forall fun _ _ => he
    have hn : g z y - g w y ≠ 0 := by
      rw [hg₀, hg₀]
      exact sub_ne_zero.mpr fun h => he (Subtype.ext h)
    filter_upwards [((hga z).continuousAt.sub (hga w).continuousAt).eventually_ne hn] with t ht hh
    exact (ht (sub_eq_zero.mpr hh)).elim
  apply hinj.and
  apply eventually_of_tuples hpy hay
  intro b hb
  have hq'' := eventually_all.mpr fun i => hqy i b hb
  have hd'' := eventually_all.mpr fun j => hdy j b hb
  have he : ∀ᶠ t in 𝓝 (y, b), ∀ j, ∀ h : b j ∈ L y,
      (Polynomial.derivative^[(k ⟨b j, h⟩).val] (p t.1)).eval (t.2 j) = 0 →
        t.2 j = g ⟨b j, h⟩ t.1 := by
    apply eventually_all.mpr
    intro j
    by_cases hj : b j ∈ L y
    · have hc : ContinuousAt (fun t : Vec d × Vec m => (t.1, t.2 j)) (y, b) := by fun_prop
      exact (hc.eventually (hg ⟨b j, hj⟩)).mono fun _ ht _ => ht
    · exact Eventually.of_forall fun _ h => (hj h).elim
  filter_upwards [hq'', hd'', he] with t hqt hdt het htu
  have hindex (j) : {i | (q i t.1).eval (t.2 j) = 0} = {i | (q i y).eval (b j) = 0} :=
    Set.ext fun i => hqt i htu j
  have hsel (j) : t.2 j ∈ L t.1 ↔ b j ∈ L y := by
    unfold L
    rw [mem_rootSet_tuple htu, mem_rootSet_tuple hb, hindex]
    simp
  have hval (j) (hj : b j ∈ L y) : t.2 j = g ⟨b j, hj⟩ t.1 :=
    het j hj ((hdt _ htu j).mpr (hder ⟨b j, hj⟩))
  ext w
  constructor
  · intro hw
    obtain ⟨j, rfl⟩ := ((mem_rootSet_tuple htu).mp hw).1
    have hj := (hsel j).mp hw
    exact Finset.mem_image.mpr ⟨⟨b j, hj⟩, Finset.mem_univ _, (hval j hj).symm⟩
  · intro hw
    obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨j, hj⟩ := ((mem_rootSet_tuple hb).mp z.property).1
    have hj' : b j ∈ L y := hj.symm ▸ z.property
    have hz : (⟨b j, hj'⟩ : ↥(L y)) = z := Subtype.ext hj
    rw [← hz, ← hval j hj']
    exact (hsel j).mpr hj'

theorem generic_card_rootSet :
    ∀ᶠ y in generic x, ∀ᶠ t in 𝓝 y,
      (rootSet Q (p t) (fun i => q i t)).card = (rootSet Q (p y) (fun i => q i y)).card := by
  classical
  filter_upwards [generic_branches hp hq hap haq Q] with y hy
  obtain ⟨g, _, h⟩ := hy
  filter_upwards [h] with t ht
  rw [ht.2, Finset.card_image_of_injective _ ht.1, Finset.card_univ, Fintype.card_coe]

theorem generic_analytic_rootProduct :
    ∀ᶠ t in generic x, ∀ w : ℂ, AnalyticAt ℂ
      (fun tz : Vec d × ℂ => ∏ z ∈ rootSet Q (p tz.1) (fun i => q i tz.1), (tz.2 - z)) (t, w) := by
  classical
  filter_upwards [generic_branches hp hq hap haq Q] with t ht w
  obtain ⟨g, ha, he⟩ := ht
  have hg : AnalyticAt ℂ (fun tz : Vec d × ℂ => ∏ z, (tz.2 - g z tz.1)) (t, w) :=
    Finset.analyticAt_fun_prod _ fun z _ => analyticAt_snd.sub ((ha z).1.comp_of_eq analyticAt_fst rfl)
  refine hg.congr ?_
  filter_upwards [continuous_fst.continuousAt.eventually he] with tz htz
  rw [htz.2, Finset.prod_image htz.1.injOn]

end

end ZilberPink.RootElimination
