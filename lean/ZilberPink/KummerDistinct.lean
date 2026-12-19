import ZilberPink.LineApproxFinite
import ZilberPink.KummerRounding

/-!
# Two coprime approximations

Sample one more disjoint disk than the degree of
the first irreducible polynomial. It cannot have
a root in all of them.
-/

namespace ZilberPink.Precision.LineApprox

open Polynomial
noncomputable section

private theorem coprime_of_root {f g : Polynomial ℤ} (hg : Irreducible g) (hd : g.natDegree ≠ 0)
    {z : ℂ} (hz : (poly g).eval z = 0) (hf : (poly f).eval z ≠ 0) :
    IsCoprime (realPoly f) (realPoly g) := by
  let k := algebraMap ℤ ℚ
  let l := algebraMap ℚ ℝ
  have he (p : Polynomial ℤ) : (p.map k).map l = realPoly p := by
    rw [Polynomial.map_map,Subsingleton.elim (l.comp k) (Int.castRingHom ℝ)]
  have hi : Irreducible (g.map k) := (hg.isPrimitive hd).irreducible_iff_irreducible_map_fraction_map.mp hg
  have h : ¬ g.map k ∣ f.map k := by
    intro hd
    have hh := Polynomial.map_dvd l hd
    rw [he,he] at hh
    have hh' := Polynomial.map_dvd (algebraMap ℝ ℂ) hh
    rw [realPoly_map,realPoly_map] at hh'
    obtain ⟨p,hp⟩ := hh'
    exact hf (by rw [hp,eval_mul,hz,zero_mul])
  rw [← he,← he]
  exact ((hi.coprime_iff_not_dvd.mpr h).symm).map (Polynomial.mapRingHom l)

variable (t : ℂ) {δ η B : ℝ}

private def grid (t : ℂ) (η : ℝ) (i : ℕ) : ℂ := t + ((2*η*(i:ℝ) : ℝ):ℂ)

private theorem distance_grid (hη : 0 ≤ η) (i j : ℕ) :
    dist (grid t η i) (grid t η j) = 2*η*|(i:ℝ)-(j:ℝ)| := by
  unfold grid
  rw [dist_add_left,dist_eq_norm,← Complex.ofReal_sub,← mul_sub,Complex.norm_real,Real.norm_eq_abs,
    abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*η)]

private theorem grid_injective (hη : 0 ≤ η) {n : ℕ} (x : Fin n → ℂ)
    (h : ∀ i : Fin n, dist (grid t η i) (x i) < η) : Function.Injective x := by
  intro i j he
  by_contra hn
  have hh : 1 ≤ |(i.val:ℝ)-(j.val:ℝ)| := by
    exact_mod_cast Int.one_le_abs (show (i.val:ℤ) - (j.val:ℤ) ≠ 0 by omega)
  have hp := dist_triangle (grid t η i) (x i) (grid t η j)
  rw [distance_grid t hη,dist_comm (x i)] at hp
  have hi := h i
  rw [he] at hi hp
  linarith only [hp,hi,h j,le_mul_of_one_le_right (show 0 ≤ 2*η by positivity) hh]

def GoodFactor (t : ℂ) (δ B : ℝ) (f : Polynomial ℤ) : Prop :=
  Irreducible f ∧ f.natDegree ≠ 0 ∧ size f ≤ B ∧ ∃ z, (poly f).eval z = 0 ∧ ‖t-z‖ ≤ δ

theorem exists_coprime_pair (hη : 0 < η) (hB : 0 ≤ B) (hδ : (2*B+1)*η ≤ δ)
    (h : ∀ s : ℂ, dist t s ≤ δ → ∃ (f : Polynomial ℤ) (z : ℂ), Irreducible f ∧
      f.natDegree ≠ 0 ∧ size f ≤ B ∧ (poly f).eval z = 0 ∧ ‖s-z‖ < η) :
    ∃ f g, GoodFactor t δ B f ∧ GoodFactor t δ B g ∧ IsCoprime (realPoly f) (realPoly g) := by
  classical
  have h₀ : η ≤ δ := by nlinarith
  obtain ⟨f,z,hf,hd,hb,hz,ht⟩ := h t (by rw [dist_self]; linarith)
  have he (i : Fin (f.natDegree+1)) : dist t (grid t η i) + η ≤ δ := by
    have hi : (i.val:ℝ) ≤ B :=
      (Nat.cast_le.mpr (Nat.le_of_lt_succ i.isLt)).trans ((degree_le_size hf.ne_zero).trans hb)
    have hh := distance_grid t hη.le 0 i
    rw [show grid t η 0 = t by simp [grid],Nat.cast_zero,zero_sub,abs_neg,abs_of_nonneg (Nat.cast_nonneg _)] at hh
    nlinarith [mul_le_mul_of_nonneg_left hi hη.le]
  choose g x hg hd' hb' hx hs using (fun i : Fin (f.natDegree+1) => h (grid t η i) (by linarith [he i]))
  have hi := grid_injective t hη.le x (fun i => by simpa only [dist_eq_norm] using hs i)
  have hne : ∃ i, (poly f).eval (x i) ≠ 0 := by
    by_contra! hall
    have hh := Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero (poly f) hi hall (by simp [degree_poly])
    exact poly_ne hf.ne_zero hh
  obtain ⟨i,hne⟩ := hne
  have hh := dist_triangle t (grid t η i) (x i)
  rw [dist_eq_norm t (x i),dist_eq_norm (grid t η i)] at hh
  exact ⟨f,g i,⟨hf,hd,hb,z,hz,ht.le.trans h₀⟩,⟨hg i,hd' i,hb' i,x i,hx i,by linarith [hs i,he i]⟩,
    coprime_of_root (hg i) (hd' i) (hx i) hne⟩

end
end ZilberPink.Precision.LineApprox
