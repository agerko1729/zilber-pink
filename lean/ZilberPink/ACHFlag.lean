import ZilberPink.ACHSections
import ZilberPink.FlagMatch

/-!
# Lifting the extended determinant lines to a flag frame

Select independent sections starting with the highest Hodge
indices. All additions are tested at the origin.
-/

namespace ZilberPink.Coordinates.HodgeMinors

open Matrix Filter
open scoped Topology Matrix.Norms.Elementwise

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}
  {B H U : ℂ → Mat r}

private theorem select_sections
    (h : ∀ p : ℤ, ∃ (k : ℕ) (e : Rows r k) (s : Fin k → ℂ → Vec r),
      Select a p e ∧ (∀ i, Section a B p (s i)) ∧ LinearIndependent ℂ (fun i => s i 0))
    (S : Finset (Fin r)) :
    ∃ z : Fin r → ℂ → Vec r, (∀ i ∈ S, Section a B (a i) (z i)) ∧ LinearIndepOn ℂ (fun i => z i 0) S := by
  classical
  induction S using Finset.strongInduction with
  | H S ih =>
    rcases S.eq_empty_or_nonempty with rfl | hn
    · exact ⟨0,by simp,by simp⟩
    obtain ⟨i,hi,hmin⟩ := S.exists_min_image a hn
    let T := S.erase i
    obtain ⟨z,hz,hli⟩ := ih T (Finset.erase_ssubset hi)
    obtain ⟨k,e,s,he,hs,hin⟩ := h (a i)
    let V := Submodule.span ℂ (Set.range (fun j : T => z j.val 0))
    have hdim : Module.finrank ℂ V < k := by
      have hu : LinearIndependent ℂ (fun j : T => z j.val 0) := hli
      rw [show V = _ from rfl,finrank_span_eq_card hu,Fintype.card_coe]
      exact (Finset.card_lt_card (Finset.erase_ssubset hi)).trans_le (he.card_le hmin)
    obtain ⟨j,hj⟩ : ∃ j, s j 0 ∉ V := by
      by_contra! hv
      have hu : Submodule.span ℂ (Set.range (fun j => s j 0)) ≤ V :=
        Submodule.span_le.mpr (Set.range_subset_iff.mpr hv)
      have hh := Submodule.finrank_mono hu
      rw [finrank_span_eq_card hin,Fintype.card_fin] at hh
      exact hdim.not_ge hh
    let z' := Function.update z i (s j)
    have heq (l) (hl : l ∈ T) : z' l = z l := Function.update_of_ne (Finset.ne_of_mem_erase hl) _ _
    refine ⟨z',fun l hl => ?_,?_⟩
    · by_cases hli' : l = i
      · subst l; simpa [z'] using hs j
      have ht : l ∈ T := Finset.mem_erase.mpr ⟨hli',hl⟩
      rw [heq _ ht]; exact hz _ ht
    have hu : LinearIndepOn ℂ (fun l => z' l 0) T := hli.congr fun l hl => congrFun (heq l hl).symm 0
    have hv : Submodule.span ℂ ((fun l => z' l 0) '' (T:Set _)) ≤ V := by
      apply Submodule.span_le.mpr
      rintro _ ⟨l,hl,rfl⟩
      exact Submodule.subset_span ⟨⟨l,hl⟩,congrFun (heq l hl).symm 0⟩
    rw [← Finset.insert_erase hi,Finset.coe_insert]
    exact hu.insert (fun hh => hj (by simpa [z'] using hv hh))

private theorem flags {A C : Mat r} (hA : A.det ≠ 0) (hC : C.det ≠ 0)
    (h : ∀ j, C.col j ∈ step a A (a j)) : ∀ p, step a C p = step a A p := by
  have he : flagMatch a A C = 0 := by
    funext ⟨i,j⟩
    change (if a i < a j then (A.adjugate * C) i j else 0) = 0
    by_cases hl : a i < a j
    · rw [if_pos hl]
      have hz := (mem_step_iff a A (isUnit_iff_ne_zero.mpr hA) _ _).mp (h j) i hl.not_ge
      change (A⁻¹ * C) i j = 0 at hz
      rw [Matrix.inv_def,Ring.inverse_eq_inv,Matrix.smul_mul,Matrix.smul_apply,smul_eq_mul] at hz
      exact (mul_eq_zero.mp hz).resolve_left (inv_ne_zero hA)
    exact if_neg hl
  exact fun p => ((flagMatch_eq_zero a hA hC).mp he p).symm

/-- A basis of analytic sections at the center for every step gives a
single analytic frame respecting all the steps on the punctured disk. -/
theorem flag_extension_of_sections
    (h : ∀ᶠ t in 𝓝[≠] (0:ℂ), (B t).det ≠ 0)
    (hsec : ∀ p : ℤ, ∃ (k : ℕ) (e : Rows r k) (s : Fin k → ℂ → Vec r),
      Select a p e ∧ (∀ i, Section a B p (s i)) ∧ LinearIndependent ℂ (fun i => s i 0)) :
    ∃ F : ℂ → Mat r, AnalyticAt ℂ F 0 ∧ (F 0).det ≠ 0 ∧
      ∀ᶠ t in 𝓝[≠] (0:ℂ), (F t).det ≠ 0 ∧ ∀ p, step a (F t) p = step a (B t) p := by
  obtain ⟨z,hz,hli⟩ := select_sections hsec Finset.univ
  let F : ℂ → Mat r := fun t i j => z j t i
  have hf : AnalyticAt ℂ F 0 := analyticAt_pi_iff.mpr fun i => analyticAt_pi_iff.mpr fun j =>
    analyticAt_pi_iff.mp (hz j (Finset.mem_univ j)).1 i
  rw [Finset.coe_univ,linearIndepOn_univ_iff] at hli
  have hd : (F 0).det ≠ 0 := ((isUnit_iff_isUnit_det _).mp
    (linearIndependent_cols_iff_isUnit.mp (show LinearIndependent ℂ (F 0).col from hli))).ne_zero
  refine ⟨F,hf,hd,?_⟩
  have hh := (continuous_id.matrix_det.continuousAt.comp hf.continuousAt).eventually_ne hd
  filter_upwards [h,hh.filter_mono nhdsWithin_le_nhds,eventually_all.mpr (fun i => (hz i (Finset.mem_univ i)).2)]
    with t ht hd' hu
  exact ⟨hd',flags ht hd' hu⟩

theorem flag_extension_of_tests
    (h : ∀ᶠ t in 𝓝[≠] (0:ℂ), HasBranch w a Q H U t ∧ Polarized w a Q (H t) ∧ (U t).det ≠ 0)
    (hb : ∀ (p : ℤ) (k : ℕ) (e : Rows r k), Select a p e →
      ∀ s l b, Tendsto (fun t => test w a Q H U e s l b t * ‖t‖) (𝓝[≠] 0) (𝓝 0)) :
    ∃ F : ℂ → Mat r, AnalyticAt ℂ F 0 ∧ (F 0).det ≠ 0 ∧
      ∀ᶠ t in 𝓝[≠] (0:ℂ), (F t).det ≠ 0 ∧ ∀ p, step a (F t) p = step a (U t * H t) p := by
  have hsec (p : ℤ) : ∃ (k : ℕ) (e : Rows r k) (s : Fin k → ℂ → Vec r), Select a p e ∧
      (∀ i, Section a (fun t => U t * H t) p (s i)) ∧ LinearIndependent ℂ (fun i => s i 0) := by
    obtain ⟨k,e,he⟩ := exists_select a p
    obtain ⟨g,hg,hn,hh⟩ := he.wedge_extension h (hb p k e he)
    obtain ⟨s,hs,hi⟩ := he.exists_sections hg hn hh
    exact ⟨k,e,s,he,hs,hi⟩
  apply flag_extension_of_sections (B := fun t => U t * H t) _ hsec
  filter_upwards [h] with t ht
  rw [det_mul]
  exact mul_ne_zero ht.2.2 ht.2.1.basis

end ZilberPink.Coordinates.HodgeMinors
