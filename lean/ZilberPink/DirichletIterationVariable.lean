import ZilberPink.DirichletIterationMean
import ZilberPink.DirichletIterationOps

/-!
# Variable weights in the last matrix average
-/

namespace ZilberPink.Energy.Dirichlet.Weighted

open Function Filter Set Matrix Hermitian
open scoped Topology ContDiff Matrix.Norms.Frobenius ComplexOrder
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α : Type} {x : E} {r : ℕ} {c : ℂ} {b : ℝ}

theorem Sector.combine {A B : Mat r} (ha : Sector b A) (hc : Sector b B) (hb : 0 ≤ b)
    {t : ℝ} (ht : |t| < 1) : Sector b (Weighted.combine t A B) := by
  obtain ⟨hl,hr⟩ := abs_lt.mp ht
  exact ha.convex hc hb (by linarith : 0 ≤ (1+t)/2) (by linarith : 0 ≤ (1-t)/2) (by ring)

theorem Sector.four {H : Fin 4 → Mat r} {s : ℝ} (h : Small c s) (hb : 0 ≤ b)
    (hp : ∀ i, Sector b (H i)) : Sector b (Weighted.four c s H) :=
  ((hp 0).combine (hp 1) hb h.1).combine
    ((hp 2).combine (hp 3) hb (by simpa only [neg_mul,abs_neg] using h.2)) hb (by simp)

theorem Sector.mean {H : Fin 4 → Mat r} {s : ℝ} (h : Small c s) (hb : 0 < b)
    (hp : ∀ i, Sector b (H i)) : Sector b (Weighted.mean c s H) :=
  (Sector.four h hb.le hp).combine ((Sector.four h hb.le (fun i => (hp i).inverse hb)).inverse hb) hb.le (by simp)

namespace BoundedJets

variable {s : α → E → ℝ} {H : Fin 4 → α → E → Mat r} {A B : α → E → Mat r}

theorem combine (hs : BoundedJets s x) (ha : BoundedJets A x) (hb : BoundedJets B x) :
    BoundedJets (fun i y => Weighted.combine (s i y) (A i y) (B i y)) x :=
  ((hs.map ((contDiff_const.add contDiff_id).div_const 2)).smul ha).add
    ((hs.map ((contDiff_const.sub contDiff_id).div_const 2)).smul hb)

theorem four (hs : BoundedJets s x) (ha : ∀ j, BoundedJets (H j) x) :
    BoundedJets (fun i y => Weighted.four c (s i y) (fun j => H j i y)) x :=
  (const 0).combine ((hs.map (contDiff_id.mul contDiff_const)).combine (ha 0) (ha 1))
    ((hs.map (contDiff_id.neg.mul contDiff_const)).combine (ha 2) (ha 3))

theorem mean (hs : BoundedJets s x) (ha : ∀ j, BoundedJets (H j) x) (hb : 0 < b)
    (h : ∀ i, Small c (s i x)) (hp : ∀ i j, Sector b (H j i x)) :
    BoundedJets (fun i y => Weighted.mean c (s i y) (fun j => H j i y)) x :=
  (const 0).combine (hs.four ha)
    ((hs.four (fun j => (ha j).inverse hb (fun i => hp i j))).inverse hb
      (fun i => Sector.four (h i) hb.le (fun j => (hp i j).inverse hb)))

theorem sum {β : Type} (J : Finset β) {f : β → α → E → ℝ} (hf : ∀ j, BoundedJets (f j) x) :
    BoundedJets (fun i y => ∑ j ∈ J, f j i y) x := by
  classical
  induction J using Finset.induction with
  | empty => simpa using const (α := α) (x := x) (0:ℝ)
  | @insert j K hj ih =>
    simp only [Finset.sum_insert hj]
    exact (hf j).add ih

theorem mass (hs : BoundedJets s x) (j : Fin 4) (c : ℂ) :
    BoundedJets (fun i y => Weighted.mass c (s i y) j) x :=
  hs.map (((contDiff_const.add (contDiff_id.mul contDiff_const)).pow 2).div_const 4)

end BoundedJets

theorem density_translate (h : Point → Mat r) (μ : Point → ℂ) (v y : Point) :
    Dirichlet.density (fun w => h (w+v)) (fun w => μ (w+v)) Z y =
      Dirichlet.density h μ Z (y+v) := by
  have hs (u : Point × Point) : speed (fun w => h (w+v)) u y = speed h u (y+v) := by
    have he := fderiv_comp_add_right (𝕜 := ℝ) (f := h) (x := y) v
    exact congrArg (fun L : Point →L[ℝ] Mat r => (h (y+v))⁻¹ * (L u.1 + Complex.I • L u.2)) he
  simp only [Dirichlet.density,deformed,area,hopf,current,Pi.mul_apply,Pi.add_apply,Pi.sub_apply,
    Pi.one_apply,Pi.inv_apply,Pi.star_apply,hs]

end
end ZilberPink.Energy.Dirichlet.Weighted
