import ZilberPink.Spectrum.Volumes.ChangeBasis

/-!
# The price of a diagonal with positive weights

A diagonal is the direct sum of its scalar entries.
In the normalization of §B1 of OpenAI, *Adelic comparison
for tensors and Hodge filtrations*, the limit of its log
price is the arithmetic mean of their logarithms times
the scalar exponent.
-/

namespace ZilberPink.Spectrum.Raw
noncomputable section
variable {ι : Type} [Fintype ι] {n : ℕ}

open Classical in
def weightedLabel (a : Fin n → ℝ) : Raw ι ℂ :=
  ⟨fun _ => Fin n, fun x => ∑ j, if (fun _ => j) = x then (Real.exp (a j) : ℂ) else 0⟩

open Classical in
theorem weightedLabel_val (a : Fin n → ℝ) (j : ι) (x : ι → Fin n) :
    (weightedLabel a).val x = if ∀ i, x i = x j then (Real.exp (a (x j)) : ℂ) else 0 := by
  have h (b : Fin n) : (fun _ => b) = x ↔ b = x j ∧ ∀ i, x i = x j := by
    constructor
    · rintro rfl; simp
    rintro ⟨rfl,hx⟩
    exact funext fun i => (hx i).symm
  by_cases hx : ∀ i, x i = x j <;> simp [weightedLabel,h,hx]

theorem weightedLabel_matrix (a : Fin n → ℝ) :
    (weightedLabel a : Raw Bool ℂ).toMatrix = Matrix.diagonal (fun i => (Real.exp (a i) : ℂ)) := by
  ext i j
  change (weightedLabel a).val (Bool.rec i j) = _
  rw [weightedLabel_val a false, Matrix.diagonal_apply]
  simp [Bool.forall_bool,eq_comm]

variable [DecidableEq ι]

open private sum_image from ZilberPink.Spectrum.Restriction in
private theorem eval_weightedLabel (a : Fin n → ℝ) (l : ι → Fin n → ℂ) :
    (weightedLabel a).eval l = ∑ j, (∏ i, l i j) * (Real.exp (a j) : ℂ) := by
  classical
  let f : Fin n → ι → Fin n := fun j _ => j
  let g : (ι → Fin n) → ℂ := fun x => ∏ i, l i (x i)
  change ∑ x, g x * (∑ j, if f j = x then (Real.exp (a j) : ℂ) else 0) = _
  rw [sum_image]

private def scalar (r : ℝ) : Raw ι ℂ := one.replace fun _ => (Real.exp r : ℂ) * 1

private theorem weightedLabel_succ (a : Fin (n+1) → ℝ) (e : Fin n ⊕ Unit ≃ Fin (n+1)) :
    ((weightedLabel (fun j => a (e (.inl j)))).plus (scalar (a (e (.inr ()))) : Raw ι ℂ)).Relabel
      (weightedLabel a) := by
  classical
  refine ⟨fun _ => e,fun x => ?_⟩
  rw [← eval_delta, ← eval_delta, eval_plus, eval_weightedLabel, eval_weightedLabel,
    ← e.sum_comp, Fintype.sum_sum_type]
  change ι → Fin n ⊕ Unit at x
  simp only [eval,scalar,one,replace,Fintype.sum_unique,mul_one]
  apply congrArg₂ (· + ·)
  · refine Finset.sum_congr rfl fun j _ => congrArg (· * (Real.exp (a (e (.inl j))) : ℂ)) ?_
    exact Finset.prod_congr rfl fun i _ => if_congr e.injective.eq_iff.symm rfl rfl
  refine congrArg (· * (Real.exp (a (e (.inr ()))) : ℂ)) ?_
  exact Finset.prod_congr rfl fun i _ => if_congr e.injective.eq_iff.symm rfl rfl

end
end ZilberPink.Spectrum.Raw

namespace ZilberPink.Spectrum.Adelic.Evaluation
open NumberField Filter
open scoped Topology
noncomputable section
variable {K : Type*} [Field K] [NumberField K] [Scaling K] [IsTotallyComplex K]
  {W : Config ℂ → ℝ} {F : ModularFamily K W} {τ : ℝ} (U : Evaluation F τ)
  (ht : 0 < τ) (hw : ∀ C, 0 ≤ W C) {n : ℕ}

theorem complex_weightedLabel (C : Config ℂ) (v : InfinitePlace K) (a : Fin n → ℝ) :
    U.complexPrice ht hw C v (Raw.weightedLabel a) =
      (∑ i, Real.exp (τ * a i / (W C + τ/2))) ^ (W C + τ/2) := by
  let w := W C + τ/2
  have hp : 0 < w := add_pos_of_nonneg_of_pos (hw C) (half_pos ht)
  have hs (b : ℝ) : U.complexPrice ht hw C v (Raw.scalar b) ^ w⁻¹ = Real.exp (τ*b/w) := by
    change U.complexPrice ht hw C v (Raw.one.replace (fun i => (Real.exp b : ℂ) * Raw.one.val i)) ^ w⁻¹ = _
    rw [U.complex_scale, U.complex_one, mul_one, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
      ← Real.exp_mul, ← Real.exp_mul, mul_comm b τ, div_eq_mul_inv]
  have he : U.complexPrice ht hw C v (Raw.weightedLabel a)^w⁻¹ = ∑ i, Real.exp (τ * a i / w) := by
    induction n with
    | zero =>
      have hz : (Raw.weightedLabel a : Raw C.leg ℂ).val = 0 := by ext; simp [Raw.weightedLabel]
      rw [(U.complex_zero ht hw C v _).mpr hz,Real.zero_rpow (inv_ne_zero hp.ne'),Fin.sum_univ_zero]
    | succ n ih =>
      let e : Fin n ⊕ Unit ≃ Fin (n+1) :=
        ((Equiv.refl _).sumCongr (Equiv.ofUnique Unit (Fin 1))).trans finSumFinEquiv
      rw [← U.complex_relabel ht hw C v (Raw.weightedLabel_succ a e), U.complex_direct_full,
        ih, hs, ← e.sum_comp, Fintype.sum_sum_type]
      simp only [Fintype.sum_unique]
  exact (Real.rpow_inv_rpow (U.complex_nonneg ht hw C v _) hp.ne').symm.trans
    (congrArg (· ^ w) he)

/-- The first derivative of the log of the sum of exponentials
at zero gives the constant term at infinite width. -/
theorem weightedLabel_limit {α : Type*} {l : Filter α} (v : InfinitePlace K)
    (C : α → Config ℂ) (hC : Tendsto (fun z => W (C z)) l atTop)
    (a : Fin n → ℝ) (hn : 0 < n) :
    Tendsto (fun z => Real.log (U.complexPrice ht hw (C z) v (Raw.weightedLabel a)) -
      (W (C z) + τ/2) * Real.log n) l (𝓝 (τ/(n:ℝ) * ∑ i, a i)) := by
  let w (z) := W (C z) + τ/2
  let f (t : ℝ) := ∑ i, Real.exp (τ*a i*t)
  have hf : f 0 = n := by simp [f]
  have hp (t : ℝ) : 0 < f t :=
    Finset.sum_pos (fun i _ => Real.exp_pos _) ⟨⟨0,hn⟩,Finset.mem_univ _⟩
  have hd : HasDerivAt f (τ * ∑ i, a i) 0 := by
    rw [Finset.mul_sum]
    refine HasDerivAt.fun_sum (fun i _ => ?_)
    simpa using ((hasDerivAt_id (0:ℝ)).const_mul (τ*a i)).exp
  have he := (hd.log (hp 0).ne').tendsto_slope_zero_right
  have hw' : Tendsto w l atTop := hC.atTop_add tendsto_const_nhds
  have hl := he.comp (tendsto_inv_atTop_nhdsGT_zero.comp hw')
  rw [hf, show (τ * ∑ i, a i) / (n:ℝ) = τ/(n:ℝ) * ∑ i, a i by ring] at hl
  refine hl.congr' (Eventually.of_forall fun z => ?_)
  simp only [Function.comp_apply,zero_add,smul_eq_mul,inv_inv]
  rw [U.complex_weightedLabel]
  change _ = Real.log (f (w z)⁻¹ ^ w z) - w z * Real.log n
  rw [Real.log_rpow (hp _),mul_sub]

end
end ZilberPink.Spectrum.Adelic.Evaluation

/-!
## Comparing exponential row weights with a two-leg diagonal

Place the entire column cloud at zero. Two fixed linear maps
recover the grouped tensor from the weighted diagonal. The
operator cost and the cost of restoring the cloud positions
are independent of the exponential weights and of the hub.
This bound is used for the determinant rule of OpenAI,
*Adelic comparison for tensors and Hodge filtrations*, §B1.
-/

namespace ZilberPink.Spectrum.Adelic.Evaluation
open NumberField Operator
noncomputable section

variable {κ : Type} [Fintype κ] [DecidableEq κ] (X : Raw (Option κ) ℂ)

private def columns : ∀ b : Bool, (Raw.merge Option.isSome X).site b →
    Fin (Fintype.card (X.site none)) → ℂ :=
  let e := Fintype.equivFin (X.site none)
  Bool.rec (fun y j => if j = e (y ⟨none,rfl⟩) then 1 else 0)
    (fun y j => X.val (Option.rec (e.symm j) (fun i => y ⟨some i,rfl⟩)))

private theorem columns_apply (a : X.site none → ℝ) (t : ℝ)
    (y : (Raw.merge Option.isSome X).Index) :
    (Raw.merge Option.isSome (X.expRow none a t)).val y =
      (Raw.weightedLabel (fun i => t * a ((Fintype.equivFin (X.site none)).symm i))).eval
        (fun b => columns X b (y b)) := by
  let e := Fintype.equivFin (X.site none)
  let k := y false ⟨none,rfl⟩
  let u (j : X.site none) : X.Index := Option.rec j (fun i => y true ⟨some i,rfl⟩)
  have he : (fun i => y i.isSome ⟨i,rfl⟩) = u k := by funext i; cases i <;> rfl
  have hp j : ∏ b, columns X b (y b) j = if j = e k then X.val (u (e.symm j)) else 0 := by
    simp [columns,e,k,u]
  rw [Raw.eval_weightedLabel]
  simp only [hp,ite_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,↓reduceIte]
  change Complex.exp ((a k : ℂ) * t) * X.val (fun i => y i.isSome ⟨i,rfl⟩) =
    X.val (u (e.symm (e k))) * (Real.exp (t * a (e.symm (e k))) : ℂ)
  rw [e.symm_apply_apply,he,Complex.ofReal_exp,Complex.ofReal_mul,mul_comm (t:ℂ),mul_comm]

variable {K : Type*} [Field K] [NumberField K] [Scaling K] [IsTotallyComplex K]
    {W : Config ℂ → ℝ} {F : ModularFamily K W} {τ : ℝ} (U : Evaluation F τ)
    (ht : 0 < τ) (hw : ∀ C, 0 ≤ W C) (hd : ∀ a b, W (Config.pair a b) = dist a b)
    [Nonempty κ] (A : Placement κ ℂ) (v : InfinitePlace K)

include hd in
theorem collapsed_expRow (X : Raw (Option κ) ℂ) (hX : X.val ≠ 0) :
    ∃ B : ℝ, ∀ (a : X.site none → ℝ) (t r : ℝ),
      Real.log (U.complexPrice ht hw (A.config r) v (X.expRow none a t)) ≤
        B + Real.log (U.complexPrice ht hw (Config.pair (A.hub r) 0) v
          (Raw.weightedLabel (fun i => t * a ((Fintype.equivFin (X.site none)).symm i)))) := by
  let m := max 1 (euclideanNorm (tensor (columns X)))
  have hm : 0 < m := zero_lt_one.trans_le (le_max_left _ _)
  let d := ∑ i, dist (A.cloud i) 0 * Real.log (Fintype.card (X.site (some i)))
  refine ⟨τ * Real.log m + d, fun a t r => ?_⟩
  let C := Config.pair (A.hub r) 0
  let x := C.point ∘ (Option.isSome : Option κ → Bool)
  let Y := X.expRow none a t
  let L : Raw Bool ℂ := Raw.weightedLabel (fun i => t * a ((Fintype.equivFin (X.site none)).symm i))
  have hc := U.complex_operator_bound ht hw C v L (Raw.merge Option.isSome Y)
    (columns X) (columns_apply X a t) hm.le
    ((complexBound_iff _ hm.le).mpr (le_max_right _ _))
  have hmove := U.complex_move ht hw v hd x (A.site r) Y
  have he : ∑ i, dist (A.site r i) (x i) * Real.log (Fintype.card (Y.site i)) = d := by
    rw [Fintype.sum_option]
    change dist (A.hub r) (A.hub r) * _ + d = d
    rw [dist_self,zero_mul,zero_add]
  rw [he,U.complex_place ht hw C v (D:=Config.of x) Option.isSome rfl] at hmove
  have h := hmove.trans (mul_le_mul_of_nonneg_right hc (Real.exp_pos d).le)
  have hy := U.complex_pos ht hw (A.config r) v (X.expRow_ne none a t hX)
  have hp : 0 < U.complexPrice ht hw C v L * m^τ :=
    (mul_pos_iff_of_pos_right (Real.exp_pos d)).mp (hy.trans_le h)
  have hh := Real.log_le_log hy h
  rw [Real.log_mul hp.ne' (Real.exp_ne_zero _),Real.log_exp,
    Real.log_mul (left_ne_zero_of_mul hp.ne') (Real.rpow_pos_of_pos hm _).ne',Real.log_rpow hm] at hh
  exact hh.trans_eq (by ring)

end
end ZilberPink.Spectrum.Adelic.Evaluation
