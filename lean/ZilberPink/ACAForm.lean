import ZilberPink.ACALeading

/-!
# Functions polynomial in one auxiliary variable

Holomorphic coefficients are germs in the disk variable. If the
polynomial vanishes frequently along one admissible approach,
then it vanishes for every auxiliary value near the disk center.
-/

namespace ZilberPink.Coordinates.LogPolynomial

open Set Filter
open scoped Topology

def coefficients : Subring (ℂ → ℂ) where
  carrier := {f | AnalyticAt ℂ f 0}
  add_mem' := fun hf hg => hf.add hg
  neg_mem' := fun hf => hf.neg
  mul_mem' := fun hf hg => hf.mul hg
  zero_mem' := analyticAt_const
  one_mem' := analyticAt_const

noncomputable def evaluate (t z : ℂ) : Polynomial coefficients →+* ℂ :=
  Polynomial.eval₂RingHom ((Pi.evalRingHom (fun _ : ℂ => ℂ) t).comp coefficients.subtype) z

def Form (f : ℂ → ℂ → ℂ) : Prop :=
  ∃ p : Polynomial coefficients, ∀ t z, evaluate t z p = f t z

namespace Form

variable {α ι : Type*} {l : Filter α} {t L : α → ℂ} {f g : ℂ → ℂ → ℂ}

theorem of_analytic {a : ℂ → ℂ} (ha : AnalyticAt ℂ a 0) : Form (fun t _ => a t) :=
  ⟨Polynomial.C ⟨a,ha⟩,fun _ _ => Polynomial.eval₂_C ..⟩

theorem const (a : ℂ) : Form (fun _ _ => a) := of_analytic analyticAt_const

theorem arg : Form (fun _ z => z) := ⟨Polynomial.X, fun _ _ => Polynomial.eval₂_X ..⟩

theorem mul (hf : Form f) (hg : Form g) : Form (fun t z => f t z * g t z) := by
  obtain ⟨p,hp⟩ := hf
  obtain ⟨q,hq⟩ := hg
  exact ⟨p*q,fun t z => by rw [map_mul,hp,hq]⟩

theorem pow (hf : Form f) (n : ℕ) : Form (fun t z => f t z ^ n) := by
  obtain ⟨p,hp⟩ := hf
  exact ⟨p^n,fun t z => by rw [map_pow,hp]⟩

theorem sum {a : ι → ℂ → ℂ → ℂ} (s : Finset ι) (ha : ∀ i, Form (a i)) :
    Form (fun t z => ∑ i ∈ s, a i t z) := by
  choose p hp using ha
  exact ⟨∑ i ∈ s,p i,fun t z => by simp only [map_sum,hp]⟩

theorem prod {a : ι → ℂ → ℂ → ℂ} (s : Finset ι) (ha : ∀ i, Form (a i)) :
    Form (fun t z => ∏ i ∈ s, a i t z) := by
  choose p hp using ha
  exact ⟨∏ i ∈ s,p i,fun t z => by simp only [map_prod,hp]⟩

theorem eventually_zero (hf : Form f) (h : Growth l t L)
    (he : ∃ᶠ x in l, f (t x) (L x) = 0) : ∀ᶠ u in 𝓝 0, ∀ z, f u z = 0 := by
  obtain ⟨p,hp⟩ := hf
  let a : ℂ → Fin (p.natDegree + 1) → ℂ := fun u i => (p.coeff i).val u
  have ha : AnalyticAt ℂ a 0 := analyticAt_pi_iff.mpr fun i => (p.coeff i).property
  have hw (u z : ℂ) : f u z = ∑ i, a u i * z ^ (i : ℕ) := by
    rw [← hp]
    unfold evaluate
    change Polynomial.eval₂ _ z p = _
    rw [Polynomial.eval₂_eq_sum_range,← Fin.sum_univ_eq_sum_range]
    rfl
  obtain hz := coefficients_zero h ha (he.mono fun x hx => (hw _ _).symm.trans hx)
  filter_upwards [hz] with u hu z
  simp [hw,hu]

end Form
end ZilberPink.Coordinates.LogPolynomial
