import ZilberPink.DiskHeightConjugation

/-!
# Finite coordinate neighborhoods specified by the height of one tuple
-/

namespace ZilberPink.Precision.DiskMoments

open Coordinates DiskObstruction Separation
noncomputable section

namespace FieldCover

namespace Heights
variable {R : Type}

variable [CommRing R] {E : CoeffField} {e : E →+* R} {i : E} {σ : R →+* ℂ}

theorem Oriented.test (h : Oriented e i σ) (x : R) {δ : ℝ} (hd : 0 < δ) :
    ∃ t : Form R, t.value (sizes σ) = 0 ∧ ∀ τ : R →+* ℂ, Oriented e i τ →
      t.value (sizes τ) < Real.log 2 → dist (τ x) (σ x) < δ := by
  obtain ⟨m,hm⟩ := exists_nat_gt (3/δ)
  have hm₀ : (0:ℝ) < m := lt_trans (by positivity) hm
  obtain ⟨y,hy⟩ := near_complex e i (σ x) (one_div_pos.mpr hm₀)
  let z := (m:R)*(x-y)
  have he (τ : R →+* ℂ) : sizes τ z = dist (τ x) (τ y)*(m:ℝ) := by
    simp only [z,sizes,map_mul,map_natCast,map_sub,norm_mul,Complex.norm_natCast,dist_eq_norm,mul_comm]
  refine ⟨.atom z,?_,fun τ hτ ht => ?_⟩
  · rw [Form.value,he,max_eq_left ((lt_div_iff₀ hm₀).mp (hy σ h)).le,Real.log_one]
  have hb : sizes τ z < 2 := (le_max_right _ _).trans_lt
    ((Real.log_lt_log_iff (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) (by norm_num)).mp ht)
  rw [he] at hb
  have ha := (lt_div_iff₀ hm₀).mp (hy τ hτ)
  rw [dist_comm] at ha
  apply (mul_lt_mul_iff_left₀ hm₀).mp
  have hu := mul_le_mul_of_nonneg_right (dist_triangle (τ x) (τ y) (σ x)) hm₀.le
  linarith only [hb,ha,hu,(div_lt_iff₀ hd).mp hm]

theorem Oriented.tests {J : Type} [Finite J] (h : Oriented e i σ) (x : J → R) (δ : J → ℝ) (hd : ∀ j, 0 < δ j) :
    ∃ t : Form R, t.value (sizes σ) = 0 ∧ ∀ τ : R →+* ℂ, Oriented e i τ →
      t.value (sizes τ) < Real.log 2 → ∀ j, dist (τ (x j)) (σ (x j)) < δ j := by
  classical
  letI := Fintype.ofFinite J
  have H (s : Finset J) : ∃ t : Form R, t.value (sizes σ) = 0 ∧ ∀ τ : R →+* ℂ, Oriented e i τ →
      t.value (sizes τ) < Real.log 2 → ∀ j ∈ s, dist (τ (x j)) (σ (x j)) < δ j := by
    induction s using Finset.induction_on with
    | empty => exact ⟨.atom 1,by simp [Form.value,sizes],by simp⟩
    | insert j s _ ih =>
      obtain ⟨a,ha,ha'⟩ := ih
      obtain ⟨b,hb,hb'⟩ := h.test (x j) (hd j)
      refine ⟨.join a b,by simp [Form.value,ha,hb],fun τ hτ h₁ k hk => ?_⟩
      obtain ⟨h₂,h₃⟩ := max_lt_iff.mp h₁
      rcases Finset.mem_insert.mp hk with rfl|hk
      · exact hb' τ hτ h₃
      exact ha' τ hτ h₂ k hk
  obtain ⟨t,ht,ht'⟩ := H Finset.univ
  exact ⟨t,ht,fun τ hτ hp j => ht' τ hτ hp j (Finset.mem_univ j)⟩

open scoped NumberField in
theorem Oriented.packet [NumberField E] (h : Oriented e i σ) {q : ℕ} {y : Fin q → R} {V : Set (Vec q)}
    (ho : IsOpen V) (hv : σ ∘ y ∈ V) :
    ∃ t : Form R, t.value (sizes σ) = 0 ∧ ∀ τ : R →+* ℂ, Oriented e i τ →
      t.value (sizes τ) < Real.log 2 → τ.comp e = σ.comp e ∧ τ ∘ y ∈ V := by
  classical
  obtain ⟨r,hr,hr'⟩ := Metric.isOpen_iff.mp ho _ hv
  obtain ⟨a,ha,ha'⟩ := h.tests y (fun _ => r) (fun _ => hr)
  let J := {φ : E →+* ℂ // φ ≠ σ.comp e}
  have hj (j : J) : ∃ b, j.1 b ≠ σ (e b) := by
    by_contra! hh
    exact j.2 (RingHom.ext hh)
  choose b hb using hj
  obtain ⟨c,hc,hc'⟩ := h.tests (e ∘ b) (fun j => dist (j.1 (b j)) (σ (e (b j)))) (fun j => dist_pos.mpr (hb j))
  refine ⟨.join a c,by simp [Form.value,ha,hc],fun τ hτ ht => ?_⟩
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp ht
  refine ⟨?_,hr' ((dist_pi_lt_iff hr).mpr (ha' τ hτ h₁))⟩
  by_contra hn
  exact lt_irrefl _ (hc' τ hτ h₂ ⟨τ.comp e,hn⟩)

end Heights
end FieldCover
end
end ZilberPink.Precision.DiskMoments
