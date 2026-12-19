import ZilberPink.ACHFlag

/-!
# Simultaneous recovery of a holomorphic flag

The Cramer sections and descending selection of `ACHSections`
and `ACHFlag` work along any nontrivial filter approaching
the origin in a complex parameter space.
-/

namespace ZilberPink.Coordinates.HodgeMinors.Relative

open Matrix Plucker Filter
open scoped Topology Matrix.Norms.Elementwise

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {l : Filter E}
    {r k : ℕ} {a : Fin r → ℤ} {p : ℤ} {B : E → Mat r} {e : Rows r k}

private def Section (l : Filter E) (a : Fin r → ℤ) (B : E → Mat r) (p : ℤ) (s : E → Vec r) : Prop :=
  AnalyticAt ℂ s 0 ∧ ∀ᶠ t in l, s t ∈ step a (B t) p

private theorem column_step (he : Select a p e) (T : Mat r) (A : Mat k) (j : Fin k) :
    (columns e T * A).col j ∈ step a T p := by
  let X := columns e 1 * A
  have ht : columns e T * A = T * X := by
    unfold X
    rw [← Matrix.mul_assoc,← columns_mul,mul_one]
  rw [ht]
  refine ⟨X.col j,fun i hi => ?_,rfl⟩
  change (∑ l, (1:Mat r) i (e l) * A l j) = 0
  refine Finset.sum_eq_zero fun l _ => ?_
  have hn : i ≠ e l := fun h => hi ((he.range i).mp ⟨l,h.symm⟩)
  simp [hn]

private theorem exists_sections [l.NeBot] (hl : l ≤ 𝓝 0) (he : Select a p e) {g : E → Rows r k → ℂ}
    (hg : AnalyticAt ℂ g 0) (hn : g 0 ≠ 0)
    (hv : ∀ᶠ t in l, ∃ c : ℂ, c ≠ 0 ∧ g t = c • wedge e (B t)) :
    ∃ s : Fin k → E → Vec r, (∀ i, Section l a B p (s i)) ∧ LinearIndependent ℂ (fun i => s i 0) := by
  obtain ⟨q,hq⟩ : ∃ q, g 0 q ≠ 0 := by
    by_contra! h
    exact hn (funext h)
  let A : E → Matrix (Fin r) (Fin k) ℂ := fun t i j => g t (Function.update q j i) / g t q
  have ha (i j) : AnalyticAt ℂ (fun t => A t i j) 0 :=
    (analyticAt_pi_iff.mp hg _).div (analyticAt_pi_iff.mp hg q) hq
  have hh : ∀ᶠ t in l, A t = columns e (B t) * ((columns e (B t)).submatrix q id)⁻¹ ∧
      ((columns e (B t)).submatrix q id).det ≠ 0 := by
    filter_upwards [hv,((analyticAt_pi_iff.mp hg q).continuousAt.eventually_ne hq).filter_mono hl]
      with t ht hne
    obtain ⟨c,hc,hv⟩ := ht
    constructor
    · ext i j
      rw [normalized_entry]
      simp only [A,hv,Pi.smul_apply,smul_eq_mul,mul_div_mul_left _ _ hc,wedge]
    change wedge e (B t) q ≠ 0
    intro hz
    simp [hv,hz] at hne
  have hnorm : (A 0).submatrix q id = 1 := by
    ext i j
    change A 0 (q i) j = (1:Mat k) i j
    by_contra hn'
    obtain ⟨t,ht,hne⟩ := (hh.and (((ha (q i) j).continuousAt.eventually_ne hn').filter_mono hl)).exists
    apply hne
    rw [ht.1]
    exact congrArg (fun T : Mat k => T i j) (mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr ht.2))
  refine ⟨fun i t => (A t).col i,fun i => ⟨analyticAt_pi_iff.mpr fun j => ha j i,?_⟩,?_⟩
  · filter_upwards [hh] with t ht
    rw [ht.1]
    exact column_step he _ _ _
  let L : Vec r →ₗ[ℂ] Vec k :=
    { toFun := fun v => v ∘ q, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  apply LinearIndependent.of_comp L
  change LinearIndependent ℂ ((A 0).submatrix q id).col
  rw [hnorm]
  exact linearIndependent_cols_of_det_ne_zero (by simp)

private theorem select_sections
    (h : ∀ p : ℤ, ∃ (k : ℕ) (e : Rows r k) (s : Fin k → E → Vec r),
      Select a p e ∧ (∀ i, Section l a B p (s i)) ∧ LinearIndependent ℂ (fun i => s i 0))
    (S : Finset (Fin r)) :
    ∃ z : Fin r → E → Vec r, (∀ i ∈ S, Section l a B (a i) (z i)) ∧ LinearIndepOn ℂ (fun i => z i 0) S := by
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

theorem frame_of_minors [l.NeBot] (hl : l ≤ 𝓝 0) (h : ∀ᶠ t in l, (B t).det ≠ 0)
    (hv : ∀ (p : ℤ) (k : ℕ) (e : Rows r k), Select a p e →
      ∃ g : E → Rows r k → ℂ, AnalyticAt ℂ g 0 ∧ g 0 ≠ 0 ∧
        ∀ᶠ t in l, ∃ c : ℂ, c ≠ 0 ∧ g t = c • wedge e (B t)) :
    ∃ F : E → Mat r, AnalyticAt ℂ F 0 ∧ (F 0).det ≠ 0 ∧
      ∀ᶠ t in l, (F t).det ≠ 0 ∧ ∀ p, step a (F t) p = step a (B t) p := by
  have hsec (p : ℤ) : ∃ (k : ℕ) (e : Rows r k) (s : Fin k → E → Vec r), Select a p e ∧
      (∀ i, Section l a B p (s i)) ∧ LinearIndependent ℂ (fun i => s i 0) := by
    obtain ⟨k,e,he⟩ := exists_select a p
    obtain ⟨g,hg,hn,hh⟩ := hv p k e he
    obtain ⟨s,hs,hi⟩ := exists_sections hl he hg hn hh
    exact ⟨k,e,s,he,hs,hi⟩
  obtain ⟨z,hz,hli⟩ := select_sections hsec Finset.univ
  let F : E → Mat r := fun t i j => z j t i
  have hf : AnalyticAt ℂ F 0 := analyticAt_pi_iff.mpr fun i => analyticAt_pi_iff.mpr fun j =>
    analyticAt_pi_iff.mp (hz j (Finset.mem_univ j)).1 i
  rw [Finset.coe_univ,linearIndepOn_univ_iff] at hli
  have hd : (F 0).det ≠ 0 := ((isUnit_iff_isUnit_det _).mp
    (linearIndependent_cols_iff_isUnit.mp (show LinearIndependent ℂ (F 0).col from hli))).ne_zero
  refine ⟨F,hf,hd,?_⟩
  have hh := (continuous_id.matrix_det.continuousAt.comp hf.continuousAt).eventually_ne hd
  filter_upwards [h,hh.filter_mono hl,eventually_all.mpr (fun i => (hz i (Finset.mem_univ i)).2)]
    with t ht hd' hu
  exact ⟨hd',flags ht hd' hu⟩

end ZilberPink.Coordinates.HodgeMinors.Relative
