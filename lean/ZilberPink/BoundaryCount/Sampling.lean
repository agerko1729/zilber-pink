import ZilberPink.BoundaryCount.Orders
import ZilberPink.PointBounds.Taylor
import ZilberPink.CommonPole.Radii

/-!
# Two consecutive separations give a common approximate relation

Keep one exponential order, then one power of a translated
polynomial. The remaining errors are relative to a pivot
coefficient and do not involve the absolute size of the parameter.
-/

namespace ZilberPink.IncidenceCount.Strip
noncomputable section
variable {I U : Type} [Fintype U] {p k : ℕ} {β X : ℝ}

private theorem sum_except {N : Type} [Fintype N] (f : N → ℂ) {B : ℝ}
    (hB : 0 ≤ B) (i : N) (h : ∀ j, j ≠ i → ‖f j‖ ≤ B) :
    ‖(∑ j, f j) - f i‖ ≤ Fintype.card N * B := by
  classical
  rw [←Finset.sum_erase_add _ _ (Finset.mem_univ i), add_sub_cancel_right]
  calc
    _ ≤ ∑ j ∈ Finset.univ.erase i, ‖f j‖ := norm_sum_le ..
    _ ≤ ∑ _j ∈ Finset.univ.erase i, B := Finset.sum_le_sum fun j hj => h j (Finset.mem_erase.mp hj).1
    _ ≤ _ := by rw [Finset.sum_const, nsmul_eq_mul]; gcongr; exact Finset.card_le_univ _

def loss (m p k : ℕ) : ℝ := m * (4*(p:ℝ)+1)*k

theorem row_error (hβ : 0 < β) (h₁ : β ≤ 1)
    (f : Fin p → U → ℂ) (T : Fin k → ℂ) (a : Fin k → U → ℂ)
    (r : Fin p) (j : U) (i : Fin k) (l : U)
    (he : ∀ b, f r b = ∑ m, T m * a m b) (hn : T i ≠ 0)
    (hfar : ∀ m, m ≠ r → ∀ b, ‖f m b‖ ≤ 4 * β * ‖f r j‖)
    (hdom : ∀ m b, ‖T m * a m b‖ ≤ (if m = i then 1 else β) * ‖T i * a i l‖)
    (Y : U → ℂ) (hy : ∀ b, ‖Y b‖ ≤ X) (h : ∑ b, (∑ m, f m b) * Y b = 0) :
    ‖∑ b, a i b * Y b‖ ≤ loss (Fintype.card U) p k * β * X * ‖a i l‖ := by
  classical
  let M := ‖T i * a i l‖
  have hM : 0 ≤ M := norm_nonneg _
  have hr : ‖f r j‖ ≤ k * M := by
    rw [he]
    calc
      _ ≤ ∑ m, ‖T m * a m j‖ := norm_sum_le ..
      _ ≤ ∑ _m : Fin k, M := Finset.sum_le_sum fun m _ =>
        (hdom m j).trans (mul_le_of_le_one_left hM (by split_ifs <;> first | rfl | assumption))
      _ = _ := by simp
  have hb (b : U) : ‖(∑ m, f m b) - T i * a i b‖ ≤ (4*(p:ℝ)+1)*k*β*M := by
    have ha := sum_except (fun m => f m b) (by positivity : 0 ≤ 4*β*‖f r j‖) r (fun m h => hfar m h b)
    have hd := sum_except (fun m => T m * a m b) (by positivity : 0 ≤ β * M) i (fun m h => by
      simpa only [if_neg h] using hdom m b)
    rw [Fintype.card_fin] at ha hd
    rw [←he] at hd
    have hh := dist_triangle (∑ m, f m b) (f r b) (T i * a i b)
    simp only [dist_eq_norm] at hh
    nlinarith only [ha, hd, hh, mul_le_mul_of_nonneg_left hr (by positivity : 0 ≤ 4*(p:ℝ)*β)]
  have heq : -(T i * (∑ b, a i b * Y b)) = ∑ b, ((∑ m, f m b) - T i * a i b)*Y b := by
    simp only [sub_mul, mul_assoc, Finset.sum_sub_distrib, h, zero_sub, Finset.mul_sum]
  apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr hn)
  calc
    _ = ‖∑ b, ((∑ m, f m b) - T i * a i b)*Y b‖ := by rw [←heq, norm_neg, norm_mul]
    _ ≤ ∑ b, ‖((∑ m, f m b) - T i * a i b)*Y b‖ := norm_sum_le ..
    _ ≤ ∑ _b : U, ((4*(p:ℝ)+1)*k*β*M)*X := Finset.sum_le_sum fun b _ => by
      rw [norm_mul]
      exact mul_le_mul (hb b) (hy b) (norm_nonneg _) (by positivity)
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, M, norm_mul, loss]; ring

theorem precision (m p k n : ℕ) :
    ∃ (l : ℕ) (A : ℝ), ∀ H ≥ A,
      (m:ℝ)^m * (H^n)^m * (loss m p k * (H^l)⁻¹ * H^n) < 1 := by
  let c := (m:ℝ)^m * loss m p k
  refine ⟨n*(m+1)+1, max 1 (c+1), fun H hH => ?_⟩
  obtain ⟨hH, h⟩ := max_le_iff.mp hH
  have h₀ : H ≠ 0 := by linarith
  calc
    _ = c/H := by rw [pow_succ, pow_mul, pow_succ]; unfold c; field_simp
    _ < _ := (div_lt_one (by linarith)).mpr (by linarith)

end
end ZilberPink.IncidenceCount.Strip

namespace ZilberPink.IncidenceCount.Strip.Model

open Polynomial
noncomputable section
variable {p d : ℕ} (M : Model p) {I U : Type} [Fintype I] [Fintype U]

def coeffs (P : U → Polynomial ℂ) (a : ℂ) (i : Fin (d+1)) (j : U) : ℂ :=
  (taylor a (P j)).coeff i.val

omit [Fintype U] in
theorem coeffs_nonzero (P : U → Polynomial ℂ) (hp : ∀ j, (P j).natDegree ≤ d)
    (a : ℂ) (j : U) (h : P j ≠ 0) : ∃ i j, coeffs (d := d) P a i j ≠ 0 := by
  refine ⟨⟨(P j).natDegree, Nat.lt_succ_of_le (hp j)⟩, j, ?_⟩
  simpa only [coeffs, coeff_taylor_natDegree] using leadingCoeff_ne_zero.mpr h

/-- With two uniform relative gaps the same translated coefficient
gives an accurate relation at each sample. -/
theorem double_dependent (P : Fin p → U → Polynomial ℂ)
    (hp : ∀ i j, (P i j).natDegree ≤ d) (z : I → ℂ) (Y : U → I → ℤ)
    (X β : ℝ) (hX : 1 ≤ X) (hβ : 0 < β) (hβ' : β ≤ 1)
    (hy : ∀ j i, ‖(Y j i:ℂ)‖ ≤ X)
    (hrel : ∀ i, ∑ j, M.value (fun m => P m j) (z i) * (Y j i:ℂ) = 0)
    (hs : (Fintype.card U:ℝ)^Fintype.card U * X^Fintype.card U *
      (loss (Fintype.card U) p (d+1)*β*X) < 1)
    (a : ℂ) (ha : ∀ t, z t ≠ a) (r : Fin p) (j : U)
    (hfar : ∀ t, M.term r (P r j) (z t) ≠ 0 ∧ ∀ m, m ≠ r → ∀ b,
      ‖M.term m (P m b) (z t)‖ ≤ 4*β*‖M.term r (P r j) (z t)‖)
    (i : Fin (d+1)) (l : U) (hl : coeffs (P r) a i l ≠ 0)
    (hb : ∀ t (m : Fin (d+1)) b, ‖(z t-a)^m.val * coeffs (P r) a m b‖ ≤
      (if m=i then 1 else β) * ‖(z t-a)^i.val * coeffs (P r) a i l‖) :
    ¬LinearIndependent ℂ (fun j t => (Y j t:ℂ)) := by
  classical
  let B := coeffs (d := d) (P r) a
  apply dependent_of_one_row Y (B i) l hX hy (δ:=loss (Fintype.card U) p (d+1)*β*X*‖B i l‖)
  · intro t
    let w := z t
    let c := Complex.exp (-w)^M.n r * M.U r (Complex.exp (-w))
    let T (b : Fin (d+1)) := c * (w-a)^b.val
    let f m b := M.term m (P m b) w
    have hc (b) : f r b = c * (P r b).eval w := by unfold f term c; ring
    have hn : T i ≠ 0 := by
      have h : f r j ≠ 0 := (hfar t).1
      rw [hc] at h
      exact mul_ne_zero (left_ne_zero_of_mul h) (pow_ne_zero _ (sub_ne_zero.mpr (ha t)))
    have he (b : U) : f r b = ∑ m, T m * B m b := by
      have hd : (taylor a (P r b)).natDegree < d+1 := by rw [natDegree_taylor]; exact Nat.lt_succ_of_le (hp r b)
      have hv : (P r b).eval w = (taylor a (P r b)).eval (w-a) := by rw [taylor_eval, sub_add_cancel]
      rw [hc, hv, eval_eq_sum_range' hd, ←Fin.sum_univ_eq_sum_range, Finset.mul_sum]
      exact Finset.sum_congr rfl fun m _ => by unfold T B coeffs; ring
    refine row_error hβ hβ' f T B r j i l he hn (hfar t).2 ?_ _ (fun b => hy b t) (hrel t)
    intro m b
    have hx := mul_le_mul_of_nonneg_left (hb t m b) (norm_nonneg c)
    simpa only [T, mul_assoc, norm_mul, mul_left_comm] using hx
  have ht := mul_lt_mul_of_pos_right hs (norm_pos_iff.mpr hl)
  simpa only [mul_assoc, one_mul] using ht

end
end ZilberPink.IncidenceCount.Strip.Model

/-! Group samples by nearest mark and by a winning index. -/

namespace ZilberPink.IncidenceCount.Strip

open Real
noncomputable section
variable {I J : Type} [Fintype J] {H : ℝ} {S : Finset ℂ} {E : Finset I} {z : I → ℂ}

theorem winner (hE : E.Nonempty) (hS : S.Nonempty) (W : I → J → Prop)
    (h : ∀ i ∈ E, (∀ a ∈ S, H ≤ dist (z i) a) → ∃ j, W i j)
    (hc : (S.card:ℝ)*(Fintype.card J+1) ≤ H) :
    ∃ F ⊆ E, F.Nonempty ∧ (E.card:ℝ) ≤ H * F.card ∧ ∃ a ∈ S,
      (∀ i ∈ F, ∀ b ∈ S, dist (z i) a ≤ dist (z i) b) ∧
      ((∀ i ∈ F, dist (z i) a ≤ H) ∨ ∃ j, ∀ i ∈ F, H ≤ dist (z i) a ∧ W i j) := by
  classical
  let L := S ×ˢ (Finset.univ : Finset (Option J))
  have hn : L.Nonempty := hS.product Finset.univ_nonempty
  have hl (i : I) : ∃ p ∈ L, (∀ b ∈ S, dist (z i) p.1 ≤ dist (z i) b) ∧
      (i ∈ E → (p.2 = none → dist (z i) p.1 ≤ H) ∧
        (∀ j, p.2 = some j → H ≤ dist (z i) p.1 ∧ W i j)) := by
    obtain ⟨a, ha, hm⟩ := S.exists_min_image (dist (z i)) hS
    have ht (t : Option J) : (a, t) ∈ L := Finset.mem_product.mpr ⟨ha, Finset.mem_univ _⟩
    by_cases hi : i ∈ E
    swap
    · exact ⟨(a, none), ht _, hm, fun h => (hi h).elim⟩
    rcases le_total (dist (z i) a) H with hd|hd
    · exact ⟨(a, none), ht _, hm, fun _ => ⟨fun _ => hd, by simp⟩⟩
    obtain ⟨j, hj⟩ := h i hi (fun b hb => hd.trans (hm b hb))
    exact ⟨(a, some j), ht _, hm, fun _ => ⟨by simp, fun _ he => ⟨hd, Option.some.inj he ▸ hj⟩⟩⟩
  choose f hf hm hp using hl
  have ht : (0:ℝ) < L.card := by exact_mod_cast hn.card_pos
  have he : (0:ℝ) < E.card := by exact_mod_cast hE.card_pos
  obtain ⟨p, ha, hh⟩ := Finset.exists_le_card_fiber_of_nsmul_le_card_of_maps_to (fun i _ => hf i) hn
    (show L.card • ((E.card:ℝ)/L.card) ≤ E.card by rw [nsmul_eq_mul, mul_div_cancel₀ _ ht.ne'])
  let F := E.filter (fun i => f i = p)
  have hF : F.Nonempty := Finset.card_pos.mp (by exact_mod_cast (div_pos he ht).trans_le hh)
  have hg : (L.card:ℝ) ≤ H := by simpa [L] using hc
  have hk : (E.card:ℝ) ≤ H*F.card :=
    (((div_le_iff₀ ht).mp hh).trans_eq (mul_comm ..)).trans (by gcongr)
  refine ⟨F, Finset.filter_subset _ _, hF, hk, p.1, (Finset.mem_product.mp ha).1, ?_, ?_⟩
  · intro i hi
    rw [←(Finset.mem_filter.mp hi).2]
    exact hm i
  cases h : p.2 with
  | none =>
    left
    intro i hi
    obtain ⟨hi, he⟩ := Finset.mem_filter.mp hi
    rw [←he] at h ⊢
    exact (hp i hi).1 h
  | some j =>
    right
    refine ⟨j, fun i hi => ?_⟩
    obtain ⟨hi, he⟩ := Finset.mem_filter.mp hi
    rw [←he] at h ⊢
    exact (hp i hi).2 j h

def Room (S : Finset ℂ) (z : I → ℂ) (H D ρ : ℝ) (E F : Finset I) : Prop :=
  ∃ a ∈ E, ((∀ i ∈ F, dist (z i) (z a) ≤ ρ) ∨
    ∃ r : ℝ, 0 < r ∧ (∀ b ∈ S, D ≤ dist (z a) b ∧ 4*r ≤ dist (z a) b) ∧
      ∀ i ∈ F, dist (z i) (z a) ≤ r/H)

/-- Translate and scale a growing disk into a fixed annulus. -/
theorem absolute_cluster (ρ : ℝ) (hρ : 0 < ρ) :
    ∃ B : ℝ, ∀ H ≥ B, ∀ (I : Type) (E : Finset I) (z : I → ℂ) (a : ℂ),
      E.Nonempty → (∀ i ∈ E, dist (z i) a ≤ H) →
      ∃ F ⊆ E, (E.card:ℝ) ≤ H^9 * F.card ∧ ∃ b ∈ E, ∀ i ∈ F, dist (z i) (z b) ≤ ρ := by
  classical
  refine ⟨max 7203 (3/ρ), ?_⟩
  intro H hH I E z a hE hz
  obtain ⟨hH, hH'⟩ := max_le_iff.mp hH
  have h₁ : 1 ≤ H := by linarith
  have h₀ : 0 < H := by linarith
  let c : ℂ := a-(2*H:ℝ)
  let u i := (z i-c)/(↑(3*H):ℂ)
  have hc : dist a c = 2*H := by
    rw [dist_eq_norm, show a-c = ↑(2*H:ℝ) by unfold c; ring, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hu (i) (hi : i ∈ E) : 1/3 ≤ ‖u i‖ ∧ ‖u i‖ ≤ 1 := by
    unfold u
    rw [norm_div, ←dist_eq_norm, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      le_div_iff₀ (by positivity), div_le_one (by positivity)]
    have ht := dist_triangle a (z i) c
    rw [dist_comm a (z i), hc] at ht
    exact ⟨by linarith [hz i hi], by linarith [hz i hi, dist_triangle (z i) a c]⟩
  have he : exp (-2) ≤ 1/3 := by
    rw [exp_neg, one_div]
    exact inv_anti₀ (by norm_num) (by linarith [add_one_le_exp 2])
  obtain ⟨F, hF, b, hb, r, hr, hr', _, h, h'⟩ := annulus_cluster {0} E u (by simp) hE (by norm_num : (1:ℝ) ≤ 2)
    (show 2 ≤ H^2 by nlinarith) (fun i hi => (hu i hi).2)
    (by simpa only [Finset.mem_singleton, forall_eq, sub_zero] using fun i hi => he.trans (hu i hi).1)
  refine ⟨F, hF, h'.trans ?_, b, hF hb, fun i hi => ?_⟩
  · simp only [Finset.card_singleton, Nat.cast_one, mul_one]
    have ht : H ≤ H^5 := by simpa using pow_le_pow_right₀ h₁ (by decide : 1 ≤ 5)
    rw [show H^9 = H^5 * (H^2)^2 by ring]
    gcongr
    linarith
  have hv := h i hi
  rw [show u i-u b=(z i-z b)/(↑(3*H):ℂ) by unfold u; ring,
    norm_div, ←dist_eq_norm, Complex.norm_real, Real.norm_of_nonneg (by positivity), div_le_iff₀ (by positivity)] at hv
  calc
    _ ≤ (r/H^2)*(3*H) := hv
    _ ≤ 3/H := by rw [show r/H^2*(3*H) = r*(3/H) by field_simp]; exact mul_le_of_le_one_left (by positivity) hr'
    _ ≤ _ := (div_le_iff₀ h₀).mpr (by linarith [(div_le_iff₀ hρ).mp hH'])

def logDist (z a : ℂ) : ℂ := -(Real.log (dist z a) : ℝ)

theorem relative_cluster {a w : ℂ} {D ρ : ℝ} (hE : E.Nonempty) (hH : 2 ≤ H)
    (hD : 0 < D) (ha : a ∈ S) (hc : 2401*(S.card:ℝ) ≤ H)
    (hz : ∀ i ∈ E, D ≤ dist (z i) a ∧ ∀ b ∈ S, dist (z i) a ≤ dist (z i) b)
    (hl : ∀ i ∈ E, dist (logDist (z i) a) w ≤ H) :
    ∃ F ⊆ E, (E.card:ℝ) ≤ H^6 * F.card ∧ Room S z H D ρ E F := by
  classical
  obtain ⟨j, hj, hm⟩ := E.exists_max_image (fun i => dist (z i) a) hE
  let P := dist (z j) a
  have hp : 0 < P := hD.trans_le (hz j hj).1
  let u (t : ℂ) := (t-a)/(P:ℂ)
  have hu (s t : ℂ) : ‖u s-u t‖ = dist s t/P := by
    rw [dist_eq_norm, show u s-u t=(s-t)/(P:ℂ) by unfold u; ring,
      norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp]
  have he (i) (hi : i ∈ E) : exp (-(2*H)) ≤ dist (z i) a / P := by
    have hd : dist (logDist (z i) a) (logDist (z j) a) ≤ 2*H := by
      have := dist_triangle (logDist (z i) a) w (logDist (z j) a)
      rw [dist_comm w] at this
      linarith [hl i hi, hl j hj]
    have h := Complex.re_le_norm (logDist (z i) a - logDist (z j) a)
    rw [←dist_eq_norm, Complex.sub_re] at h
    have ht := h.trans hd
    simp only [logDist, Complex.neg_re, Complex.ofReal_re] at ht
    rw [le_div_iff₀ hp, ←exp_log hp, ←exp_add, ←exp_log (hD.trans_le (hz i hi).1), exp_le_exp]
    linarith
  obtain ⟨F, hF, b, hb, r, hr, _, h₀, h₂, hh⟩ := annulus_cluster (S.image u) E (fun i => u (z i))
    (Finset.mem_image.mpr ⟨a, ha, by simp [u]⟩) hE (by linarith : 1 ≤ 2*H) hH
    (by
      intro i hi
      change ‖u (z i)‖ ≤ 1
      rw [←sub_zero (u (z i)), show (0:ℂ) = u a by simp [u], hu, div_le_one hp]
      exact hm i hi)
    (by
      intro i hi _ hs
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hs
      rw [hu]
      exact (he i hi).trans (div_le_div_of_nonneg_right ((hz i hi).2 b hb) hp.le))
  refine ⟨F, hF, hh.trans ?_, b, hF hb, .inr ⟨r*P, mul_pos hr hp, fun c hc => ?_, fun i hi => ?_⟩⟩
  · have hq : 2401*((S.image u).card:ℝ) ≤ H :=
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr Finset.card_image_le) (by norm_num)).trans hc
    have ht : 1+2*H ≤ H^3 := by nlinarith only [hH, sq_nonneg (H-2), mul_nonneg (by linarith : 0 ≤ H-2) (sq_nonneg H)]
    rw [show H^6 = H * H^3 * H^2 by ring]
    gcongr
  · have h := h₀ _ (Finset.mem_image_of_mem u hc)
    rw [hu, le_div_iff₀ hp, mul_assoc] at h
    exact ⟨(hz b (hF hb)).1.trans ((hz b (hF hb)).2 c hc), h⟩
  have h := h₂ i hi
  rw [hu, div_le_iff₀ hp] at h
  exact h.trans_eq (by ring)

end
end ZilberPink.IncidenceCount.Strip

/-! Use exponential separation a second time on the logarithm of the
distance to a marked point. It now distinguishes ordinary powers. -/

namespace ZilberPink.IncidenceCount.Strip

open Polynomial
noncomputable section
variable {U : Type} [Fintype U]

private theorem score_log (n : ℕ) (c z a : ℂ) (h : 0 < dist z a) :
    score n (Polynomial.C c) (logDist z a) = ‖(z-a)^n*c‖ := by
  simp only [score, eval_C, logDist, Complex.neg_re, Complex.ofReal_re, neg_mul_neg, Real.exp_nat_mul,
    Real.exp_log h, norm_mul, norm_pow, ←dist_eq_norm]

theorem polynomial_groups (k l : ℕ) :
    ∃ B : ℝ, ∀ H ≥ B, ∀ (A : Fin k → U → ℂ), (∃ i j, A i j ≠ 0) →
      ∀ (I : Type) (E : Finset I) (z : I → ℂ) (a : ℂ),
      E.Nonempty → (∀ i ∈ E, 0 < dist (z i) a) →
      ∃ F ⊆ E, F.Nonempty ∧ (E.card:ℝ) ≤ H*F.card ∧
        ((∃ w : ℂ, ∀ i ∈ F, dist (logDist (z i) a) w ≤ H) ∨
          ∃ i j, A i j ≠ 0 ∧ ∀ t ∈ F, ∀ b c,
          ‖(z t-a)^b.val * A b c‖ ≤ (if b=i then 1 else (H^l)⁻¹) * ‖(z t-a)^i.val * A i j‖) := by
  classical
  let J := Fin k × U
  let m := Fintype.card J
  obtain ⟨B, hB⟩ := power_marks 0 0 l
  refine ⟨max B ((m*2+1)*(m+1)), ?_⟩
  rintro H hH A ⟨i, j, hij⟩ I E z a hE hz
  let f t := logDist (z t) a
  let n (j : J) := j.1.val
  let Q (j : J) := Polynomial.C (A j.1 j.2)
  obtain ⟨S, hS, h⟩ := hB H ((le_max_left ..).trans hH) J n Q (by simp [Q])
    ⟨(i, j), by simpa [Q] using hij⟩ (E.image f) (by
      rintro _ hv
      obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hv
      simp [f, logDist])
  let S' := insert 0 S
  have hs : S'.card ≤ m*2+1 := (Finset.card_insert_le ..).trans (Nat.succ_le_succ hS)
  have hc : (S'.card:ℝ)*(m+1) ≤ H := by
    refine le_trans ?_ ((le_max_right ..).trans hH)
    gcongr
    exact_mod_cast hs
  let v (t : I) (b : J) := ‖(z t-a)^b.1.val*A b.1 b.2‖
  let W t (b : J) := 0 < v t b ∧ ∀ c : J, v t c ≤ (if c.1=b.1 then 1 else (H^l)⁻¹)*v t b
  have hw (t) (ht : t ∈ E) (hfar : ∀ a ∈ S', H ≤ dist (f t) a) : ∃ b, W t b := by
    obtain ⟨b, hb, hb'⟩ := h _ (Finset.mem_image_of_mem f ht) (fun a ha => hfar a (Finset.mem_insert_of_mem ha))
    have he (j) : score (n j) (Q j) (f t) = v t j := score_log _ _ _ _ (hz t ht)
    refine ⟨b, he b ▸ hb, fun c => ?_⟩
    simpa only [he, n, Fin.val_inj, zero_add, pow_zero] using hb' c
  obtain ⟨F, hF, hF', hcard, w, _, _, hu⟩ := winner hE (Finset.insert_nonempty ..) W hw hc
  refine ⟨F, hF, hF', hcard, ?_⟩
  rcases hu with hu|⟨⟨i, j⟩, hu⟩
  · exact .inl ⟨w, hu⟩
  right
  refine ⟨i, j, ?_, fun t ht b c => (hu t ht).2.2 (b, c)⟩
  obtain ⟨t, ht⟩ := hF'
  exact right_ne_zero_of_mul (norm_pos_iff.mp (hu t ht).2.1)

namespace Model
variable {p : ℕ} (M : Model p)

theorem order_groups (C : ℝ) (d l Q : ℕ) :
    ∃ A B : ℝ, ∀ H ≥ B, ∀ (P : Fin p → U → Polynomial ℂ),
      (∀ i j, (P i j).natDegree ≤ d) → (∃ i j, P i j ≠ 0) →
      ∀ (I : Type) (E : Finset I) (z : I → ℂ) (S : Finset ℂ),
      E.Nonempty → S.card ≤ Q → (∀ i ∈ E, A ≤ (z i).re ∧ |(z i).im| ≤ C) →
      ∃ F ⊆ E, F.Nonempty ∧ (E.card:ℝ) ≤ H*F.card ∧ ∃ a : ℂ,
        ((∀ i ∈ F, dist (z i) a ≤ H) ∨
          ∃ r j, (∀ i ∈ F, H ≤ dist (z i) a ∧ ∀ b ∈ S, dist (z i) a ≤ dist (z i) b) ∧
            ∀ t ∈ F, M.term r (P r j) (z t) ≠ 0 ∧ ∀ m, m ≠ r → ∀ b,
              ‖M.term m (P m b) (z t)‖ ≤ 4*(H^l)⁻¹*‖M.term r (P r j) (z t)‖) := by
  classical
  let J := Fin p × U
  let m := Fintype.card J
  let N := 1+Q+m*(2*d+2)
  obtain ⟨B, hB⟩ := power_marks C d l
  obtain ⟨A, hA⟩ := M.bounds
  refine ⟨A, max 1 (max B ((N:ℝ)*(m+1))), ?_⟩
  rintro H hH P hP ⟨i, j, hij⟩ I E z S hE hS hz
  simp only [max_le_iff] at hH
  have hp : 0 ≤ (H^l)⁻¹ := by have := hH.1; positivity
  obtain ⟨R, hR, h⟩ := hB H hH.2.1 J (fun x => M.n x.1) (fun x => P x.1 x.2)
    (fun x => hP _ _) ⟨(i, j), hij⟩ (E.image z) (by
      rintro _ hv
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hv
      exact (hz t ht).2)
  let S' := insert 0 (S ∪ R)
  have hc : (S'.card:ℝ)*(m+1) ≤ H := by
    have he : S'.card ≤ N := by
      have ht := Finset.card_union_le S R
      have h' := Finset.card_insert_le 0 (S ∪ R)
      unfold S' N m; omega
    exact le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr he) (by positivity)) hH.2.2
  let f i r j := M.term r (P r j) (z i)
  let W i (x : J) := f i x.1 x.2 ≠ 0 ∧ ∀ m, m ≠ x.1 → ∀ j, ‖f i m j‖ ≤ 4*(H^l)⁻¹*‖f i x.1 x.2‖
  have hw (t) (ht : t ∈ E) (hfar : ∀ a ∈ S', H ≤ dist (z t) a) : ∃ b, W t b := by
    obtain ⟨⟨r, j⟩, hb, hb'⟩ := h _ (Finset.mem_image_of_mem z ht)
      (fun a ha => hfar a (Finset.mem_insert_of_mem (Finset.mem_union_right _ ha)))
    have hv (i j) := (hA (z t) (hz t ht).1 i (P i j)).2
    have hr : score (M.n r) (P r j) (z t) / 2 ≤ ‖f t r j‖ := (hv r j).1
    refine ⟨(r, j), norm_pos_iff.mp ((half_pos hb).trans_le hr), fun m hm b => ?_⟩
    have hx := hb' (m, b)
    rw [if_neg (M.inj.ne hm)] at hx
    have h₁ : score (M.n m) (P m b) (z t) ≤ (H^l)⁻¹ * score (M.n r) (P r j) (z t) := hx
    have h₂ : ‖f t m b‖ ≤ 2 * score (M.n m) (P m b) (z t) := (hv m b).2
    change ‖f t m b‖ ≤ 4*(H^l)⁻¹*‖f t r j‖
    nlinarith only [h₁, h₂, mul_le_mul_of_nonneg_left hr hp]
  obtain ⟨F, hF, hF', hcard, a, _, hm, h⟩ := winner hE (Finset.insert_nonempty ..) W hw hc
  refine ⟨F, hF, hF', hcard, a, ?_⟩
  rcases h with h|⟨⟨r, j⟩, h⟩
  · exact .inl h
  exact .inr ⟨r, j, fun i hi => ⟨(h i hi).1, fun b hb => hm i hi b
    (Finset.mem_insert_of_mem (Finset.mem_union_left _ hb))⟩, fun i hi => (h i hi).2⟩

end Model
end
end ZilberPink.IncidenceCount.Strip

/-!
# A sample on an unbounded strip

Group twice by a common index, first by exponential order
and then by a power of the translated polynomial. A
competition on either scale gives a disk. Otherwise the
two consecutive separations force every full-sized integer minor to vanish.
-/

namespace ZilberPink.IncidenceCount.Strip
open Set
noncomputable section

variable {I : Type} {S S' : Finset ℂ} {E E' F : Finset I} {z : I → ℂ} {H D ρ : ℝ}

theorem Room.mono (h : Room S z H D ρ E F) (hs : S' ⊆ S) (he : E ⊆ E') :
    Room S' z H D ρ E' F := by
  obtain ⟨a, ha, h|⟨r, hr, h, h'⟩⟩ := h
  · exact ⟨a, he ha, .inl h⟩
  exact ⟨a, he ha, .inr ⟨r, hr, fun b hb => h b (hs hb), h'⟩⟩

namespace Model
variable {p : ℕ} (M : Model p) {U : Type} [Fintype U]

theorem strip_cluster (d n Q : ℕ) (C D ρ : ℝ) (hD : 0 < D) (hρ : 0 < ρ) :
    ∃ A B : ℝ, ∀ H ≥ B, ∀ (P : Fin p → U → Polynomial ℂ),
      (∀ i j, (P i j).natDegree ≤ d) → (∃ i j, P i j ≠ 0) →
      ∀ (I : Type) (E : Finset I) (z : I → ℂ) (Y : U → I → ℤ) (S : Finset ℂ),
      E.Nonempty → S.card ≤ Q → (∀ i ∈ E, A ≤ (z i).re ∧ |(z i).im| ≤ C) →
      (∀ i ∈ E, ∀ j, ‖(Y j i:ℂ)‖ ≤ H^n) →
      (∀ i ∈ E, ∑ j, M.value (fun m => P m j) (z i) * (Y j i:ℂ) = 0) →
      ∃ G ⊆ E, (E.card:ℝ) ≤ H^10*G.card ∧ (Room S z H D ρ E G ∨
        ¬LinearIndependent ℂ (fun j (i : G) => (Y j i.val:ℂ))) := by
  classical
  obtain ⟨l, L, hL⟩ := precision (Fintype.card U) p (d+1) n
  obtain ⟨A, B, hB⟩ := M.order_groups (U:=U) C d l Q
  obtain ⟨R, hR⟩ := polynomial_groups (U:=U) (d+1) l
  obtain ⟨V, hV⟩ := absolute_cluster ρ hρ
  refine ⟨A, max (max 2 D) (max (max L B) (max (max R V) (2401*((Q:ℝ)+1)))), ?_⟩
  intro H hH P hP hP' I E z Y S hE hS hz hy hrel
  simp only [max_le_iff] at hH
  obtain ⟨⟨hh, hd⟩, ⟨hL', hB'⟩, ⟨hR', hV'⟩, hQ⟩ := hH
  have h₁ : 1 ≤ H := one_le_two.trans hh
  have h₀ : 0 < H := zero_lt_one.trans_le h₁
  obtain ⟨F, hF, hF', he, a, h⟩ := hB H hB' P hP hP' I E z S hE hS hz
  have hcard {G : Finset I} (hg : (F.card:ℝ) ≤ H^9*G.card) : (E.card:ℝ) ≤ H^10*G.card := by
    rw [show H^10 = H*H^9 by ring, mul_assoc]
    exact he.trans (mul_le_mul_of_nonneg_left hg h₀.le)
  rcases h with h|⟨r, j, h, hfar⟩
  · obtain ⟨G, hG, hG', b, hb, hg⟩ := hV H hV' I F z a hF' h
    exact ⟨G, hG.trans hF, hcard hG', .inl ⟨b, hF hb, .inl hg⟩⟩
  have hp : P r j ≠ 0 := by
    obtain ⟨i, hi⟩ := hF'
    intro hh
    exact (hfar i hi).1 (by simp [term, hh])
  let R := coeffs (d := d) (P r) a
  have ht (i) (hi : i ∈ F) : 0 < dist (z i) a := h₀.trans_le (h i hi).1
  obtain ⟨G, hG, hG', hc, hr⟩ := hR H hR' R (coeffs_nonzero _ (hP r) a j hp) I F z a hF' ht
  rcases hr with ⟨w, hw⟩|⟨i, b, hb, ha⟩
  · let T := insert a S
    have hq : 2401*(T.card:ℝ) ≤ H := by
      have : T.card ≤ Q+1 := (Finset.card_insert_le ..).trans (Nat.succ_le_succ hS)
      refine le_trans ?_ hQ
      gcongr
      exact_mod_cast this
    obtain ⟨K, hK, hk, hroom⟩ := relative_cluster (ρ:=ρ) (S:=T) hG' hh hD (Finset.mem_insert_self ..) hq
      (fun i hi => ⟨hd.trans (h i (hG hi)).1, fun b hb => by
        rcases Finset.mem_insert.mp hb with rfl|hb
        · exact le_rfl
        exact (h i (hG hi)).2 b hb⟩) hw
    refine ⟨K, hK.trans (hG.trans hF), hcard ?_, .inl (hroom.mono (Finset.subset_insert ..) (hG.trans hF))⟩
    calc
      _ ≤ H*(H^6*K.card) := hc.trans (mul_le_mul_of_nonneg_left hk h₀.le)
      _ ≤ _ := by rw [←mul_assoc, ←pow_succ']; gcongr; norm_num
  refine ⟨G, hG.trans hF, hcard (hc.trans ?_), .inr ?_⟩
  · exact mul_le_mul_of_nonneg_right (by simpa using (pow_le_pow_right₀ h₁ (by omega : 1 ≤ 9))) (by positivity)
  exact M.double_dependent P hP (fun t : G => z t.val) (fun j (t : G) => Y j t.val)
    (H^n) ((H^l)⁻¹) (one_le_pow₀ h₁) (by positivity) (inv_le_one_of_one_le₀ (one_le_pow₀ h₁))
    (fun j i => hy i.val (hF (hG i.property)) j) (fun i => hrel i.val (hF (hG i.property)))
    (hL H hL') a (fun i => dist_pos.mp (ht i.val (hG i.property))) r j
    (fun i => hfar i.val (hG i.property)) i b hb (fun t => ha t.val t.property)

end Model
end
end ZilberPink.IncidenceCount.Strip
