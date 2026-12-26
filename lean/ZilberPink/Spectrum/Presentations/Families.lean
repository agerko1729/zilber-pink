import ZilberPink.Spectrum.Presentations.Generators
import ZilberPink.Spectrum.Presentations.Asymptotic
import ZilberPink.Spectrum.Presentations.Order

/-!
# The lattice of presentations at a common scale

At each index the two systems may have different lists of
variables from the same finite catalogue. Both lists must have
polynomial size and total dimension bounded by a multiple of
the common scale. Individual volumes need not converge.
See §B2 of OpenAI, *Adelic comparison for tensors and Hodge
filtrations*.
-/

namespace ZilberPink.Spectrum.Presentation
open Filter
open scoped Topology
noncomputable section
variable {α : Type*} {l : Filter α}

/-- Arithmetic and cloud data for the whole calculation. -/
structure Scales (l : Filter α) where
  P : α → Data
  s : α → ℝ
  pos : ∀ i, 0 < s i
  B : α → ℝ
  large : Tendsto B l atTop
  sizes : ∃ C : ℝ, ∀ᶠ i in l, (P i).τ ≤ 1/Real.sqrt (B i) ∧
    (Fintype.card (P i).κ : ℝ) ≤ C ∧ (∑ j, |(P i).h j|) ≤ C/Real.sqrt (B i)

variable (M : Scales l) (V : α → Type) [∀ i, Fintype (V i)]

structure Family where
  sys : ∀ i, System (M.P i).X (V i)
  size : ∃ (C : ℝ) (d : ℕ), ∀ᶠ i in l,
    ((M.P i).count (sys i) : ℝ) ≤ (M.B i + 1)^d ∧ ((M.P i).dimension (sys i) : ℝ) ≤ C*M.s i

namespace Family
variable {M V} (A B : Family M V)

@[ext] theorem ext (h : A.sys = B.sys) : A = B := by
  cases A
  cases B
  cases h
  rfl

def join : Family M V where
  sys i := (A.sys i).join (B.sys i)
  size := by
    obtain ⟨C,d,h⟩ := A.size
    obtain ⟨C',d',h'⟩ := B.size
    refine ⟨C+C',max d d' + 1,?_⟩
    filter_upwards [h,h',M.large.eventually (eventually_ge_atTop 1)] with i hi hj hb
    rw [Data.count_join,Data.dimension_join,Nat.cast_add,Nat.cast_add,add_mul]
    refine ⟨?_,add_le_add hi.2 hj.2⟩
    have hp : 1 ≤ M.B i + 1 := by linarith
    have he := hi.1.trans (pow_le_pow_right₀ hp (le_max_left d d'))
    have he' := hj.1.trans (pow_le_pow_right₀ hp (le_max_right d d'))
    rw [pow_succ]
    exact (add_le_add he he').trans (by nlinarith only [hb,one_le_pow₀ hp (n:=max d d')])

def meet : Family M V := ⟨fun i => (A.sys i).meet (B.sys i),(A.join B).size⟩

def shift (a : ℝ) : Family M V :=
  ⟨fun i => (A.sys i).scale (a/(M.P i).τ),A.size⟩

def original (i : α) := (M.P i).original (A.sys i) / M.s i

def corrected (i : α) := (M.P i).volume (A.sys i) (M.s i) / M.s i

/-- The volume in the ordered group, using the original row volumes. -/
def value := Asymptotic.mk l A.original

theorem value_eq : A.value = Asymptotic.mk l A.corrected := by
  obtain ⟨C,d,h⟩ := A.size
  obtain ⟨C',h'⟩ := M.sizes
  have ht : Tendsto (fun i => 2*(C'/Real.sqrt (M.B i))*(1+(max C 0)^2)) l (𝓝 0) := by
    have hb : Tendsto (fun i => C'/Real.sqrt (M.B i)) l (𝓝 0) :=
      tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp M.large)
    simpa only [mul_zero,zero_mul] using (hb.const_mul 2).mul_const (1+(max C 0)^2)
  refine (Asymptotic.mk_eq _ _ _).mpr (squeeze_zero_norm' ?_ ht)
  filter_upwards [h,h'] with i hi hi'
  rw [Real.norm_eq_abs,original,corrected,← sub_div,abs_div,abs_of_pos (M.pos i)]
  exact ((M.P i).correction (A.sys i) (M.s i) (M.pos i) (le_max_right C 0)
    (hi.2.trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (M.pos i).le))).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hi'.2.2 (by norm_num)) (by positivity))

theorem le_join : A.value ≤ (A.join B).value := by
  rw [value_eq,value_eq]
  apply Asymptotic.mk_le_of_eventually_le
  exact Eventually.of_forall fun i =>
    div_le_div_of_nonneg_right ((M.P i).le_join (A.sys i) (B.sys i) _).1 (M.pos i).le

theorem valuation :
    (A.join B).value + (A.meet B).value = A.value + B.value := by
  simp only [value_eq,← map_add]
  apply congrArg
  funext i
  simp only [Pi.add_apply,corrected,join,meet,← add_div]
  exact congrArg (· / M.s i) ((M.P i).valuation _ _ _)

/-- Structural comparisons use coefficients of modulus at most one. -/
def step := ∀ᶠ i in l, (A.sys i).Literal (B.sys i) 1

/-- Inclusions can use larger coefficients if their weighted logs tend to zero. -/
theorem literal {b : α → ℝ} (hb : Tendsto (fun i => (M.P i).τ * Real.log (b i)) l (𝓝 0))
    (h : ∀ᶠ i in l, 1 ≤ b i ∧ (A.sys i).Literal (B.sys i) (b i)) :
    (A.join B).value = B.value := by
  obtain ⟨C,d,hs⟩ := (A.join B).size
  obtain ⟨K,hk⟩ := M.sizes
  let R := max C K
  rw [value_eq,value_eq,Asymptotic.mk_eq]
  refine squeeze_zero' ?_ ?_ (Adelic.Evaluation.inclusionCost_decay R d M.large hb)
  · exact Eventually.of_forall fun i => sub_nonneg.mpr
      (div_le_div_of_nonneg_right ((M.P i).le_join (A.sys i) (B.sys i) _).2 (M.pos i).le)
  filter_upwards [h,hs,hk,M.large.eventually (eventually_ge_atTop 2)] with i hi hsize hp hB
  obtain ⟨hcount,hd⟩ := hsize
  change ((M.P i).count ((A.sys i).join (B.sys i)) : ℝ) ≤ _ at hcount
  rw [Data.count_join] at hcount
  have hA := (Nat.cast_le.mpr (Nat.le_add_right _ _)).trans hcount
  have hB' := (Nat.cast_le.mpr (Nat.le_add_left _ _)).trans hcount
  unfold corrected
  rw [← sub_div]
  exact (M.P i).comparison (A.sys i) (B.sys i) (M.s i) hB hp.1
    (hp.2.2.trans (div_le_div_of_nonneg_right (le_max_right C K) (Real.sqrt_nonneg _)))
    (hp.2.1.trans (le_max_right C K)) hA hB' (M.pos i)
    (hd.trans (mul_le_mul_of_nonneg_right (le_max_left C K) (M.pos i).le)) hi.1 hi.2

theorem mono (h : A.step B) : A.value ≤ B.value :=
  (A.le_join B).trans_eq (A.literal B (b:=fun _ => 1)
    (by simp only [Real.log_one,mul_zero]; exact tendsto_const_nhds) (h.mono fun _ hi => ⟨le_rfl,hi⟩))

end Family

/-- All the structural maps and the valuation in the abstract
calculus come from the specified systems and their generators. -/
def Scales.calculus : Calculus (Family M V) (Asymptotic l) where
  join := Family.join
  meet := Family.meet
  v := Family.value
  inc := Family.step
  refl A := Eventually.of_forall fun i => System.Literal.refl (A.sys i)
  left_join A B := Eventually.of_forall fun i => System.Literal.left_join (A.sys i) (B.sys i)
  right_join A B := Eventually.of_forall fun i => System.Literal.right_join (A.sys i) (B.sys i)
  meet_left A B := Eventually.of_forall fun i => System.Literal.meet_left (A.sys i) (B.sys i)
  meet_right A B := Eventually.of_forall fun i => System.Literal.meet_right (A.sys i) (B.sys i)
  join_le ha hb := (ha.and hb).mono fun _ h => h.1.join_le h.2
  le_meet ha hb := (ha.and hb).mono fun _ h => h.1.le_meet h.2
  join_mono ha hb := (ha.and hb).mono fun _ h => h.1.join_mono h.2
  meet_mono ha hb := (ha.and hb).mono fun _ h => h.1.meet_mono h.2
  mono h := Family.mono _ _ h
  val := Family.valuation

theorem Scales.order_iff (A B : Family M V) :
    (M.calculus V).point A ≤ (M.calculus V).point B ↔
      Tendsto (fun i => (A.join B).original i - B.original i) l (𝓝 0) :=
  Asymptotic.mk_eq l _ _

end
end ZilberPink.Spectrum.Presentation
