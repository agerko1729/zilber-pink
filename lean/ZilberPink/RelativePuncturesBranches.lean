import ZilberPink.AABBranches

/-!
# A criterion for local branches with repeated roots

If the number of roots missed by each derivative is locally
constant, the pattern persists on all nearby enumerations.
Each distinct root then has a local holomorphic continuation.
-/

namespace ZilberPink.PathCover.PolynomialOpen

open Filter Coordinates RootElimination MvPolynomial
open scoped Topology

variable {n m : ℕ} {f : Polynomial (Poly n)} {x : Vec n}

noncomputable def missed (p : Polynomial ℂ) (k : ℕ) : ℕ :=
  badCount p (fun _ : Unit => Polynomial.derivative^[k] p)

private theorem missed_tuple (p : Polynomial ℂ) (k : ℕ) {b : Vec m}
    (hb : Finset.univ.val.map b = p.roots) :
    missed p k = (Finset.univ.filter fun i => (Polynomial.derivative^[k] p).eval (b i) ≠ 0).card := by
  classical
  rw [missed,badCount,← hb,Multiset.countP_map]
  simp only [exists_const]
  rfl

private theorem pattern_of_missed {p : Vec n → Polynomial ℂ}
    (hp : ∀ᶠ y in 𝓝 x, (p y).Monic ∧ (p y).natDegree = m)
    (ha : ∀ k, AnalyticAt ℂ (fun y => (p y).coeff k) x) (k : ℕ)
    (hc : ∀ᶠ y in 𝓝 x, missed (p y) k = missed (p x) k) (b : Vec m)
    (hb : Finset.univ.val.map b = (p x).roots) :
    ∀ᶠ t in 𝓝 (x,b), Finset.univ.val.map t.2 = (p t.1).roots →
      ∀ j, (Polynomial.derivative^[k] (p x)).eval (b j) = 0 →
        (Polynomial.derivative^[k] (p t.1)).eval (t.2 j) = 0 := by
  classical
  let S := fun (t : Vec n × Vec m) => Finset.univ.filter fun j =>
    (Polynomial.derivative^[k] (p t.1)).eval (t.2 j) ≠ 0
  have he : ∀ᶠ t in 𝓝 (x,b), S (x,b) ⊆ S t := by
    apply (eventually_all_finset _).mpr
    intro j hj
    have ht : ContinuousAt (fun t : Vec n × Vec m => (t.1,t.2 j)) (x,b) := by fun_prop
    have h := (analytic_eval (derivative_bound hp k) (analytic_derivative_coeff ha k) (b j)).continuousAt.comp_of_eq ht rfl
    exact (h.eventually_ne (Finset.mem_filter.mp hj).2).mono fun _ hv =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,hv⟩
  filter_upwards [he,continuous_fst.continuousAt.eventually hc] with t ht hcc htu j hj
  by_contra hn
  have hcard : (S t).card = (S (x,b)).card := (missed_tuple _ _ htu).symm.trans (hcc.trans (missed_tuple _ _ hb))
  have hs := Finset.eq_of_subset_of_card_le ht hcard.le
  have hm : j ∈ S t := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩
  rw [← hs] at hm
  exact (Finset.mem_filter.mp hm).2 hj

theorem good_of_missed (hm : f.Monic)
    (hc : ∀ᶠ y in 𝓝 x, ∀ k : Fin f.natDegree,
      missed (f.map (eval y)) k.val = missed (f.map (eval x)) k.val) : x ∈ good f := by
  classical
  refine mem_interior_iff_mem_nhds.mpr ?_
  filter_upwards [eventually_eventually_nhds.mpr hc] with y hy
  let p := fun t => f.map (eval t)
  have hp : ∀ᶠ t in 𝓝 y, (p t).Monic ∧ (p t).natDegree = f.natDegree :=
    Eventually.of_forall fun _ => ⟨hm.map _,hm.natDegree_map _⟩
  have ha (j) : AnalyticAt ℂ (fun t => (p t).coeff j) y := by
    simp only [p,Polynomial.coeff_map]
    exact AnalyticAt.aeval_mvPolynomial (analyticAt_pi_iff.mp analyticAt_id) _
  have hz (z : roots f y) : (p y).eval z.val = 0 :=
    (Polynomial.mem_roots (hm.map _).ne_zero).mp (Multiset.mem_toFinset.mp z.property)
  choose g k hga hg₀ hder hg using fun z : roots f y => multiple_branch hp ha (hz z)
  refine ⟨g,fun z => ⟨hga z,hg₀ z⟩,?_⟩
  apply eventually_of_tuples hp ha
  intro b hb
  have hm' (j) : b j ∈ roots f y := Multiset.mem_toFinset.mpr (by rw [← hb]; simp)
  let z := fun j => (⟨b j,hm' j⟩ : roots f y)
  have he : ∀ᶠ t in 𝓝 (y,b), ∀ j, Finset.univ.val.map t.2 = (p t.1).roots → t.2 j = g (z j) t.1 := by
    apply eventually_all.mpr
    intro j
    have ht : ContinuousAt (fun t : Vec n × Vec f.natDegree => (t.1,t.2 j)) (y,b) := by fun_prop
    have hkk := hy.mono fun _ hu => (hu (k (z j))).trans (hy.self_of_nhds (k (z j))).symm
    filter_upwards [ht.eventually (hg (z j)),pattern_of_missed hp ha _ hkk b hb] with t hgt hpt htu
    exact hgt (hpt htu j (hder (z j)))
  filter_upwards [he] with t ht htu
  ext w
  constructor
  · intro hw
    have he : w ∈ (p t.1).roots := Multiset.mem_toFinset.mp hw
    rw [← htu] at he
    obtain ⟨j,_,rfl⟩ := Multiset.mem_map.mp he
    exact Finset.mem_image.mpr ⟨z j,Finset.mem_univ _,(ht j htu).symm⟩
  intro hw
  obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hw
  have he : u.val ∈ (p y).roots := Multiset.mem_toFinset.mp u.property
  rw [← hb] at he
  obtain ⟨j,_,hj⟩ := Multiset.mem_map.mp he
  rw [← show z j = u from Subtype.ext hj,← ht j htu]
  apply Multiset.mem_toFinset.mpr
  change t.2 j ∈ (p t.1).roots
  rw [← htu]
  simp

end ZilberPink.PathCover.PolynomialOpen
