import ZilberPink.AABFamily
import ZilberPink.GenericRootProduct
import ZilberPink.LocalChart

/-!
# Distinct holomorphic branches away from generic exceptions

The polynomial may have repeated factors. Only the distinct
roots matter in the complement.
-/

namespace ZilberPink.PathCover.PolynomialOpen

open Set Coordinates ComplexGerms Filter MvPolynomial
open scoped Topology

variable {n : ℕ} {f : Polynomial (Poly n)}

def good (f : Polynomial (Poly n)) : Set (Vec n) :=
  interior {x | ∃ g : ↥(roots f x) → Vec n → ℂ,
    (∀ z, AnalyticAt ℂ (g z) x ∧ g z x = z.val) ∧
    ∀ᶠ t in 𝓝 x, roots f t = Finset.univ.image (fun z => g z t)}

theorem generic_good (hm : f.Monic) (x : Vec n) : good f ∈ generic x := by
  classical
  let p := fun y => f.map (eval y)
  let q : Unit → Vec n → Polynomial ℂ := fun _ _ => 0
  have hp : ∀ᶠ y in 𝓝 x, (p y).Monic ∧ (p y).natDegree = f.natDegree :=
    Eventually.of_forall fun _ => ⟨hm.map _,hm.natDegree_map _⟩
  have hq : ∀ i, ∀ᶠ y in 𝓝 x, (q i y).natDegree ≤ 0 := by simp [q]
  have ha (j) : AnalyticAt ℂ (fun y => (p y).coeff j) x := by
    simp only [p,Polynomial.coeff_map]
    exact AnalyticAt.aeval_mvPolynomial (analyticAt_pi_iff.mp analyticAt_id) _
  have hb (i j) : AnalyticAt ℂ (fun y => (q i y).coeff j) x := analyticAt_const
  have h := RootElimination.generic_branches hp hq ha hb (fun _ => True)
  have he : (fun y => RootElimination.rootSet (fun _ => True) (p y) (fun i => q i y)) = roots f := by
    funext y
    simp [RootElimination.rootSet,roots,p]
  rw [he] at h
  filter_upwards [eventually_nhds_of_generic h] with y hy
  refine mem_interior_iff_mem_nhds.mpr ?_
  filter_upwards [hy] with a ha
  obtain ⟨g,hg,hg'⟩ := ha
  exact ⟨g,hg,hg'.mono fun _ ht => ht.2⟩

def overGood (f : Polynomial (Poly n)) : Set (Vec (n+1)) := Fin.tail ⁻¹' good f

theorem isOpen_overGood : IsOpen (overGood f) :=
  isOpen_interior.preimage (continuous_pi fun i => continuous_apply i.succ)

theorem generic_overGood (hm : f.Monic) (x : Vec (n+1)) : overGood f ∈ generic x := by
  obtain ⟨g,ha,hn,he⟩ := generic_good hm (Fin.tail x)
  refine ⟨g ∘ Fin.tail,ha.comp_of_eq (analyticAt_tail x) rfl,?_,(analyticAt_tail x).continuousAt.eventually he⟩
  have hc : Tendsto (fun y : Vec n => Fin.cons (x 0) y) (𝓝 (Fin.tail x)) (𝓝 x) := by
    simpa only [Fin.cons_self_tail] using
      (show Continuous (fun y : Vec n => (Fin.cons (x 0) y : Vec (n+1))) by fun_prop).tendsto (Fin.tail x)
  by_contra! h
  exact hn ((hc.eventually h).mono fun _ hy hne => hne hy)

end ZilberPink.PathCover.PolynomialOpen
