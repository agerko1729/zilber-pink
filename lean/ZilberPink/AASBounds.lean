import ZilberPink.AASIndependent
import ZilberPink.AAORoots

/-!
# Moderate reciprocals over independent coordinates
-/

namespace ZilberPink.Precision

open Filter Coordinates MvPolynomial PrimeChart
noncomputable section

variable {d : ℕ} {L : Ultrafilter ℕ} {u : ℕ → ℕ} {g : ℝ} {x : ℕ → Vec d}
    {f : ℕ → MvPolynomial (Fin (d+1)) ℂ}

theorem LowHeight.split (hf : LowHeight L u f) (i : ℕ → ℕ) :
    LowHeight L u (fun a => (finSuccEquiv ℂ d (f a)).coeff (i a)) := by
  obtain ⟨b,hb,h⟩ := hf.exists_budget
  exact ⟨b,b,b,hb,hb,hb,h.mono fun a ha => test_split ha (i a)⟩

def specializeHead (p : MvPolynomial (Fin (d+1)) ℂ) (x : Vec d) : Polynomial ℂ :=
  (finSuccEquiv ℂ d p).map (eval x)

theorem IndependentResidue.specialize_ne (hi : IndependentResidue L u g x) (hf : LowHeight L u f)
    (hn : ∀ᶠ a in (L : Filter ℕ), f a ≠ 0) : ∀ᶠ a in (L : Filter ℕ), specializeHead (f a) (x a) ≠ 0 := by
  let i := fun a => (finSuccEquiv ℂ d (f a)).natDegree
  have he : ¬ Negligible L u g (fun a => eval (x a) ((finSuccEquiv ℂ d (f a)).coeff (i a))) := by
    intro hz
    obtain ⟨a,ha,hh⟩ := (hn.and (hi _ (hf.split i) hz)).exists
    have hn' : finSuccEquiv ℂ d (f a) ≠ 0 := by simpa using ha
    exact Polynomial.leadingCoeff_ne_zero.mpr hn' (by simpa only [i,Polynomial.coeff_natDegree] using hh)
  filter_upwards [(inv_of_not_negligible he).1] with a ha hh
  apply ha
  rw [← Polynomial.coeff_map,show (finSuccEquiv ℂ d (f a)).map (eval (x a)) = 0 from hh,Polynomial.coeff_zero]

theorem IndependentResidue.inverse (hi : IndependentResidue L u g x)
    {p : ℕ → MvPolynomial (Fin d) ℂ} (hp : LowHeight L u p) :
    Moderate L u g (fun a => (eval (x a) (p a))⁻¹) := by
  by_cases he : Negligible L u g (fun a => eval (x a) (p a))
  · exact (moderate_zero L u g).congr ((hi p hp he).mono fun a ha => by simp [ha])
  exact (inv_of_not_negligible he).2

theorem IndependentResidue.specialize_bounds (hi : IndependentResidue L u g x)
    (hu : 0 ≤ g ∧ Tendsto u (L : Filter ℕ) atTop) (hx : ∀ i, Moderate L u g (fun a => x a i))
    (hf : LowHeight L u f) :
    ∃ M : ℕ → ℝ, Moderate L u g (fun a => (M a : ℂ)) ∧
      ∀ a, 0 < M a ∧ ∀ i, InBounds (M a) ((specializeHead (f a) (x a)).coeff i) := by
  classical
  let p := fun a => specializeHead (f a) (x a)
  let B := fun (z : ℂ) => ‖z‖ + ‖z⁻¹‖ + 1
  have he (a : ℕ) : ∃ j, ∀ i, B ((p a).coeff i) ≤ B ((p a).coeff j) := by
    obtain ⟨j,_,hj⟩ := Finset.exists_max_image (insert 0 (p a).support)
      (fun i => B ((p a).coeff i)) ⟨0,Finset.mem_insert_self ..⟩
    refine ⟨j,fun i => ?_⟩
    by_cases hn : (p a).coeff i = 0
    · rw [hn]
      simp only [B,inv_zero,norm_zero,zero_add]
      linarith [norm_nonneg ((p a).coeff j),norm_nonneg (((p a).coeff j)⁻¹)]
    exact hj _ (Finset.mem_insert_of_mem (Polynomial.mem_support_iff.mpr hn))
  choose j hj using he
  let M := fun a => B ((p a).coeff (j a))
  have hM (a) : 0 < M a := by unfold M B; positivity
  refine ⟨M,?_,fun a => ⟨hM a,fun i => ?_⟩⟩
  · have h₁ := (hf.split j).moderate_eval hu hx
    have h₂ := hi.inverse (hf.split j)
    simpa only [M,B,p,specializeHead,Polynomial.coeff_map,Complex.ofReal_add,Complex.ofReal_one] using
      (h₁.norm.add hu h₂.norm).add hu (moderate_one L u g)
  let z := (p a).coeff i
  have hb : ‖z‖ + ‖z⁻¹‖ + 1 ≤ M a := hj a i
  change InBounds (M a) z
  refine ⟨by linarith [norm_nonneg z⁻¹],fun hn => ?_⟩
  apply (inv_le_comm₀ (hM a) (norm_pos_iff.mpr hn)).mpr
  rw [← norm_inv]
  linarith [norm_nonneg z]

end
end ZilberPink.Precision
