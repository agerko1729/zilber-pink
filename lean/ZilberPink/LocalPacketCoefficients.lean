import ZilberPink.LocalPacketConstants
import ZilberPink.ZLClear

/-!
# Low fields for all coefficients of finitely many polynomials
-/

namespace ZilberPink.Precision.LineApprox.LocalPacket

open Polynomial
noncomputable section
open scoped NumberField

open Separation Filter
open scoped Topology

theorem field_of_clear {S : Set ℂ} {K : CoeffField} [NumberField K] {N B : ℕ}
    (hn : 0 < N) (hb : N ≤ 2^B) (hS : ∀ x ∈ S, Clear K N B x) :
    ∃ (J : CoeffField) (_ : NumberField J), Gaussian.field ≤ J ∧ S ⊆ J ∧
      Module.finrank ℚ J ≤ Module.finrank ℚ Gaussian.field * Module.finrank ℚ K ∧
      Generated J ((3*B:ℕ) * (Module.finrank ℚ Gaussian.field * Module.finrank ℚ K:ℕ)) := by
  let E := Gaussian.field ⊔ K
  haveI : NumberField E := NumberField.of_module_finite ℚ E
  have hE : Module.finrank ℚ E ≤ Module.finrank ℚ Gaussian.field * Module.finrank ℚ K :=
    IntermediateField.finrank_sup_le _ _
  let T := insert Complex.I S
  have ha : ∀ x ∈ T, Clear E N B x := by
    intro x hx
    rcases Set.mem_insert_iff.mp hx with rfl|hx
    · exact (((Gaussian.clearI.of_le (show Gaussian.field ≤ E from le_sup_left)).of_dvd (one_dvd _)).mono
        (Nat.zero_le _))
    exact (hS x hx).of_le le_sup_right
  have he : T ⊆ E := by
    intro x hx
    obtain ⟨v,hv,_⟩ := ha _ hx
    exact hv ▸ v.property
  have hh (x : E) (hx : (x:ℂ) ∈ T) : Height.logHeight₁ x ≤
      ((3*B:ℕ):ℝ) * (Module.finrank ℚ Gaussian.field * Module.finrank ℚ K:ℕ) := by
    have h := (ha _ hx).height hn hb
    have he : B+B+B = 3*B := by omega
    rw [he] at h
    refine h.trans ?_
    have hv := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
    refine (mul_le_of_le_one_right (by positivity) (by linarith)).trans ?_
    gcongr
  obtain ⟨J,hJ,hj,hje,hd,hgen⟩ := generated_subfield he hh
  refine ⟨J,hJ,IntermediateField.adjoin_le_iff.mpr ?_,(Set.subset_insert _ _).trans hj,hd.trans hE,hgen⟩
  exact Set.singleton_subset_iff.mpr (hj (Set.mem_insert _ _))

theorem low_coefficient_fields {n : ℕ} {ι : Type} [Finite ι] {l : Filter ℕ} {u : ℕ → ℕ}
    {p : ℕ → ι → MvPolynomial (Fin n) ℂ} (hu : Tendsto u l atTop) (h : ∀ i, LowHeight l u (fun a => p a i)) :
    ∃ b, Subpower l b u ∧ ∀ᶠ a in l, ∃ (E : CoeffField) (_ : NumberField E), Gaussian.field ≤ E ∧
      (∀ i j, (p a i).coeff j ∈ E) ∧ Module.finrank ℚ E ≤ b a ∧ Generated E (b a) := by
  obtain ⟨b,hb,hs⟩ := exists_common_budget hu h
  let d := Module.finrank ℚ Gaussian.field
  have hk : Subpower l (fun a => d*b a) u := (subpower_const hu d).mul hb
  let e := fun a => d*b a + 3*b a*(d*b a)
  refine ⟨e,hk.add hu (((subpower_const hu 3).mul hb).mul hk),?_⟩
  filter_upwards [hs] with a hs
  obtain ⟨K,hK,N,hb,hn,hB,hc⟩ := hs
  letI := hK
  let S := {x : ℂ | ∃ i j, (p a i).coeff j = x}
  have hS : ∀ x ∈ S, Clear K N (b a) x := by rintro x ⟨i,j,rfl⟩; exact (hc i).2 j
  obtain ⟨E,hE,hG,he,hd,hgen⟩ := field_of_clear hn hB hS
  letI := hE
  have h₁ : d*Module.finrank ℚ K ≤ d*b a := Nat.mul_le_mul_left d hb
  refine ⟨E,hE,hG,fun i j => he ⟨i,j,rfl⟩,(hd.trans h₁).trans (Nat.le_add_right _ _),hgen.mono ?_⟩
  have ht : 3*b a*(d*Module.finrank ℚ K) ≤ e a :=
    (Nat.mul_le_mul_left _ h₁).trans (Nat.le_add_left _ _)
  exact_mod_cast ht

end
end ZilberPink.Precision.LineApprox.LocalPacket
