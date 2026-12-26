import ZilberPink.Spectrum.Presentations.Variables

/-!
# Literal inclusions have negligible directed gap

The input to the estimate is a map of solutions made from
scalar combinations of variables of identical type. The conclusion
concerns the uncorrected volumes in §B2 of OpenAI, *Adelic
comparison for tensors and Hodge filtrations*. The two volumes
are subtracted after the hub limit and before the limit in B.
-/

namespace ZilberPink.Spectrum
open NumberField Presentation Filter
open scoped Topology
noncomputable section

namespace Presentation
variable {κ γ I J V : Type} [Fintype γ] (μ ν : γ → Type)
    [∀ i, Fintype (μ i)] [∀ i, Fintype (ν i)]

theorem link_count : Fintype.card (Link μ ν) ≤ Fintype.card (Sigma μ)*Fintype.card (Sigma ν) := by
  rw [← Fintype.card_prod]
  apply Fintype.card_le_of_injective (fun l : Link μ ν =>
    ((⟨l.1,l.2.1⟩ : Sigma μ),(⟨l.1,l.2.2⟩ : Sigma ν)))
  rintro ⟨i,a,b⟩ ⟨j,x,y⟩ he
  have h : i = j := congrArg (fun z => z.1.fst) he
  subst j
  have e : a = x := sigma_mk_injective (congrArg Prod.fst he)
  have f : b = y := sigma_mk_injective (congrArg Prod.snd he)
  rw [e,f]

theorem link_polynomial {B : ℝ} {d : ℕ} (hb : 2 ≤ B)
    (hx : (Fintype.card (Sigma μ):ℝ) ≤ (B+1)^d) (hy : (Fintype.card (Sigma ν):ℝ) ≤ (B+1)^d) :
    ((Fintype.card (Link μ ν)+1 : ℕ):ℝ) ≤ (B+1)^(d+d+1) := by
  have hp : 1 ≤ (B+1)^(d+d) := one_le_pow₀ (by linarith)
  have he : (Fintype.card (Link μ ν):ℝ) ≤ (B+1)^(d+d) := by
    have hl : (Fintype.card (Link μ ν):ℝ) ≤ (Fintype.card (Sigma μ):ℝ)*Fintype.card (Sigma ν) := by
      exact_mod_cast link_count μ ν
    rw [pow_add]
    exact hl.trans (mul_le_mul hx hy (Nat.cast_nonneg _) (by positivity))
  rw [Nat.cast_add_one,pow_succ]
  nlinarith only [he,hp,hb]

end Presentation

namespace Adelic.Evaluation

/-- A uniform bound for the absolute directed gap per reference dimension. -/
def inclusionCost (C B τ b : ℝ) (d : ℕ) :=
  C*((3*C+1)*(d+d+1:ℕ)*(Real.log B / Real.sqrt B) + C*(τ*Real.log b)) +
    4*(C / Real.sqrt B)*(1+C^2)

theorem inclusionCost_decay {α : Type*} {l : Filter α} {B τ b : α → ℝ} (C : ℝ) (d : ℕ)
    (hB : Tendsto B l atTop) (hb : Tendsto (fun i => τ i * Real.log (b i)) l (𝓝 0)) :
    Tendsto (fun i => inclusionCost C (B i) (τ i) (b i) d) l (𝓝 0) := by
  have hl : Tendsto (fun i => Real.log (B i) / Real.sqrt (B i)) l (𝓝 0) := by
    simpa only [Real.sqrt_eq_rpow, Function.comp_def] using
      (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ)<1/2)).tendsto_div_nhds_zero.comp hB
  have hs : Tendsto (fun i => C / Real.sqrt (B i)) l (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp hB)
  unfold inclusionCost
  simpa only [mul_zero,add_zero,zero_mul] using
    (((hl.const_mul ((3*C+1)*(d+d+1:ℕ))).add (hb.const_mul C)).const_mul C).add
      ((hs.const_mul 4).mul_const (1+C^2))

variable {K : Type*} [Field K] [NumberField K] [Scaling K] [IsTotallyComplex K]
    {W : Config ℂ → ℝ} {F : ModularFamily K W} {τ : ℝ}
    (U : Evaluation F τ) (ht : 0 < τ) (hw : ∀ C, 0 ≤ W C)
    (hd : ∀ a b, W (Config.pair a b) = dist a b)
    {κ I J V : Type} [Fintype κ] [DecidableEq κ] [Nonempty κ]
    [Fintype I] [Fintype J] [Fintype V]
    (h : κ → ℝ) (v : InfinitePlace K)
    {γ : Type} [Fintype γ] (X : γ → Type) (D : γ → κ → Type)
    [∀ t, Fintype (X t)] [∀ t j, Fintype (D t j)]
    (A : ∀ t, Matrix (X t) (∀ j, D t j) ℂ) (ha : ∀ t, Full (A t))
    (μ ν : γ → Type) [∀ t, Fintype (μ t)] [∀ t, Fintype (ν t)]
    (R : Matrix (I ⊕ V) (Register X μ) ℂ) (S : Matrix (J ⊕ V) (Register X ν) ℂ)
    (hr : Full R) (hs : Full S) (c : Link μ ν → ℂ)
    (hi : Preserves (combination (transfer X D A μ ν) c) R S)

include hd ha hr hs hi

/-- The common scale can grow arbitrarily fast. Only the variable
count must be polynomial. The sum of all variable dimensions and
the number and heights of the cloud legs have separate bounds. -/
theorem literal_inclusion {s B C b : ℝ} {d : ℕ} (hB : 2 ≤ B) (hτ : τ ≤ 1/Real.sqrt B)
    (hh : ∑ j, |h j| ≤ C/Real.sqrt B) (hk : (Fintype.card κ:ℝ) ≤ C)
    (hμ : (Fintype.card (Sigma μ):ℝ) ≤ (B+1)^d) (hν : (Fintype.card (Sigma ν):ℝ) ≤ (B+1)^d)
    (hs' : 0 < s) (hm : (Fintype.card (Register X μ ⊕ Register X ν):ℝ) ≤ C*s)
    (hb : 1 ≤ b) (hc : ∀ i, ‖c i‖ ≤ b) :
    |U.ppGap ht hw h v _ _ (R*copies X D A μ) (S*copies X D A ν)| / s ≤ inclusionCost C B τ b d := by
  have hC := (Nat.cast_nonneg _).trans hk
  have hw' : Fintype.card (I ⊕ (J ⊕ V)) ≤ Fintype.card (Register X μ ⊕ Register X ν) := by
    have hx := R.rank_le_card_width
    have hy := S.rank_le_card_width
    rw [hr,Fintype.card_sum] at hx
    rw [hs] at hy
    rw [Fintype.card_sum,Fintype.card_sum (α:=Register X μ)]
    omega
  have hr' := (Nat.cast_le.mpr hw').trans hm
  let e := cloudCost τ h (Fintype.card (Link μ ν)+1) (fun _ => b)
  let g := U.directedGap ht hw h v s _ _ (R*copies X D A μ) (S*copies X D A ν)
  have hcost := cloudCost_bounds h hB ht.le hτ hh hk (Nat.succ_pos _) (link_polynomial μ ν hB hμ hν) hb
  obtain ⟨hz,hu⟩ := U.gap_combination (transfer X D A μ ν) c ht hw hd h v s
    (copies_full X D A μ ha) (copies_full X D A ν ha) R S hr hs hi hb hc
  have he : |g|/s ≤ C*e := by
    rw [abs_of_nonneg hz,div_le_iff₀ hs']
    exact hu.trans ((mul_le_mul_of_nonneg_right hr' hcost.1).trans_eq (mul_right_comm _ _ _))
  have he' := U.gap_error ht hw hd h v _ _ (R*copies X D A μ) (S*copies X D A ν) hs' hC hr'
  let g' := U.ppGap ht hw h v _ _ (R*copies X D A μ) (S*copies X D A ν)
  have htri : |g'| ≤ |g| + |g'-g| := by simpa only [sub_zero,add_comm] using abs_sub_le g' g 0
  refine (div_le_div_of_nonneg_right htri hs'.le).trans ?_
  rw [add_div]
  unfold inclusionCost
  exact add_le_add (he.trans (mul_le_mul_of_nonneg_left hcost.2 hC))
    (he'.trans (by gcongr))

end Adelic.Evaluation
end
end ZilberPink.Spectrum

/-!
## Literal inclusions along a filter

The generators and both systems can vary with the scale, as
can the arithmetic field and the choice of local functional.
-/

namespace ZilberPink.Spectrum.Adelic.Evaluation
open NumberField Presentation Filter
open scoped Topology
noncomputable section
variable {α : Type*} {l : Filter α} {K : α → Type*} [∀ i, Field (K i)] [∀ i, NumberField (K i)]
    [∀ i, Scaling (K i)] [∀ i, IsTotallyComplex (K i)]
    {W : α → Config ℂ → ℝ} {F : ∀ i, ModularFamily (K i) (W i)} {τ B b s : α → ℝ}
    (U : ∀ i, Evaluation (F i) (τ i)) (ht : ∀ i, 0 < τ i) (hw : ∀ i C, 0 ≤ W i C)
    (hd : ∀ i x y, W i (Config.pair x y) = dist x y)
    {κ γ I J V : α → Type} [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)] [∀ i, Nonempty (κ i)]
    [∀ i, Fintype (γ i)] [∀ i, Fintype (I i)] [∀ i, Fintype (J i)] [∀ i, Fintype (V i)]
    (h : ∀ i, κ i → ℝ) (v : ∀ i, InfinitePlace (K i))
    (X : ∀ i, γ i → Type) (D : ∀ i, γ i → κ i → Type)
    [∀ i t, Fintype (X i t)] [∀ i t j, Fintype (D i t j)]
    (A : ∀ i t, Matrix (X i t) (∀ j, D i t j) ℂ)
    (μ ν : ∀ i, γ i → Type) [∀ i t, Fintype (μ i t)] [∀ i t, Fintype (ν i t)]
    (R : ∀ i, Matrix (I i ⊕ V i) (Register (X i) (μ i)) ℂ)
    (S : ∀ i, Matrix (J i ⊕ V i) (Register (X i) (ν i)) ℂ)

include hd in
theorem literal_inclusion_limit {C : ℝ} {d : ℕ}
    (hB : Tendsto B l atTop) (hb : Tendsto (fun i => τ i * Real.log (b i)) l (𝓝 0))
    (hm : ∀ᶠ i in l, τ i ≤ 1/Real.sqrt (B i) ∧ (∑ j, |h i j|) ≤ C/Real.sqrt (B i) ∧
      (Fintype.card (κ i):ℝ) ≤ C ∧ (Fintype.card (Sigma (μ i)):ℝ) ≤ (B i+1)^d ∧
      (Fintype.card (Sigma (ν i)):ℝ) ≤ (B i+1)^d ∧ 0 < s i ∧
      (Fintype.card (Register (X i) (μ i) ⊕ Register (X i) (ν i)):ℝ) ≤ C*s i ∧ 1 ≤ b i)
    (hi : ∀ᶠ i in l, (∀ t, Full (A i t)) ∧ Full (R i) ∧ Full (S i) ∧
      ∃ c : Link (μ i) (ν i) → ℂ, (∀ a, ‖c a‖ ≤ b i) ∧
        Preserves (combination (transfer (X i) (D i) (A i) (μ i) (ν i)) c) (R i) (S i)) :
    Tendsto (fun i => (U i).ppGap (ht i) (hw i) (h i) (v i) _ _
      (R i * copies (X i) (D i) (A i) (μ i)) (S i * copies (X i) (D i) (A i) (ν i)) / s i) l (𝓝 0) := by
  refine squeeze_zero_norm' ?_ (inclusionCost_decay C d hB hb)
  filter_upwards [hi,hm,hB.eventually (eventually_ge_atTop 2)] with
    i ⟨ha,hr,hs,c,hc,he⟩ ⟨hτ,hh,hk,hμ,hν,hp,hm',hb'⟩ hB'
  rw [Real.norm_eq_abs,abs_div,abs_of_pos hp]
  exact (U i).literal_inclusion (ht i) (hw i) (hd i) (h i) (v i) _ _ _ ha _ _
    _ _ hr hs c he hB' hτ hh hk hμ hν hp hm' hb' hc

end
end ZilberPink.Spectrum.Adelic.Evaluation
