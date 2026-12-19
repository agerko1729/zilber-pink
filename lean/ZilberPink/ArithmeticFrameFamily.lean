import ZilberPink.ArithmeticFrameConstants
import ZilberPink.ArithmeticFramePoles

namespace ZilberPink.ArithmeticFrame

open Set Function Filter
open scoped Topology
noncomputable section


open RiemannCover
variable {P : Finset ℂ} {n : ℕ} {M : Model P n} {G : Type} [Group G] [Finite G]
    {D : Deck M G} {h : M.IsArithmetic}

namespace Frame

variable (A : Frame D h)

def coefficient : Bool × G → M.Ω → ℂ
  | (true,g),x => (A.value x).coeff g
  | (false,g),x => (A.inverse x).coeff g

omit [Finite G] in
theorem coefficient_regular (i : Bool × G) : Regular M (A.coefficient i) := by
  rcases i with ⟨b,g⟩
  cases b
  · exact A.inverse_regular g
  · exact A.regular g

theorem number_field :
    ∃ L : IntermediateField ℚ K, FiniteDimensional ℚ L ∧
      ∀ i, ∃ F : Formulas M (A.coefficient i), F.Over L := exists_field A.coefficient_regular

variable [ConnectedSpace M.Ω]

/-- The growth at all ends is controlled before taking any representation.
The denominator can only vanish at deleted parameters. -/
theorem polynomial_bound :
    ∃ (q : Ring) (C : ℝ) (N : ℕ), 0 ≤ C ∧ (∀ z ∉ P, q.eval₂ inc z ≠ 0) ∧
      (∀ i, Good h (fun y => evaluate M y q * A.coefficient i y)) ∧
      ∀ i x, ‖A.coefficient i x‖ ≤ C * (1 + ‖(M.π x).val‖)^N / ‖evaluate M x q‖ := by
  classical
  letI := Fintype.ofFinite G
  obtain ⟨q,hq,hg⟩ := common_denominator A.coefficient_regular h D
  choose c k hc hu using fun i => (hg i).controlled.growth
  let C := ∑ i, c i
  let N := ∑ i, k i
  have hC : 0 ≤ C := Finset.sum_nonneg fun i _ => hc i
  refine ⟨q,C,N,hC,hq,hg,fun i x => ?_⟩
  have hx := hq _ (M.π x).property
  change evaluate M x q ≠ 0 at hx
  rw [le_div_iff₀ (norm_pos_iff.mpr hx),mul_comm,← norm_mul]
  refine (hu i x).trans (mul_le_mul ?_ ?_ (by positivity) hC)
  · exact Finset.single_le_sum (fun j _ => hc j) (Finset.mem_univ _)
  exact pow_le_pow_right₀ (le_add_of_nonneg_right (norm_nonneg _))
    (Finset.single_le_sum (fun j _ => Nat.zero_le (k j)) (Finset.mem_univ _))

theorem bounded_over {T : Set ℂ} (hT : IsCompact T) (ht : T ⊆ PathCover.punctured P) :
    ∃ B : ℝ, ∀ i x, (M.π x).val ∈ T → ‖A.coefficient i x‖ ≤ B := by
  obtain ⟨q,C,N,_,hq,_,hb⟩ := A.polynomial_bound
  let f (z : ℂ) := C * (1 + ‖z‖)^N / ‖(q.map inc).eval z‖
  have hf : ContinuousOn f T := by
    refine (continuous_const.mul ((continuous_const.add continuous_norm).pow N)).continuousOn.div
      (q.map inc).continuous.norm.continuousOn (fun z hz => ?_)
    rw [Polynomial.eval_map,norm_ne_zero_iff]
    exact hq z (ht hz)
  obtain ⟨B,hB⟩ := hT.bddAbove_image hf
  refine ⟨B,fun i x hx => (hb i x).trans ?_⟩
  have he := hB (mem_image_of_mem _ hx)
  unfold f at he
  rw [Polynomial.eval_map] at he
  exact he

end Frame
end
end ZilberPink.ArithmeticFrame
