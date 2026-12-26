import ZilberPink.Spectrum.Parity.Amplification
import ZilberPink.Spectrum.Square.Amplification

/-!
# Height exclusion at a fixed parity grid size

For §A8 of OpenAI, *Adelic comparison for tensors and Hodge
filtrations*, first fix the grid and its output. A decomposition
of each input power induces one on the corresponding output power.
The norm rates include the cost of the checks at infinity. The
price gap grows with the power while the cost of summing the
remainders is independent of the power.
-/

namespace ZilberPink.Spectrum.Parity
open Tensor NumberField Filter
noncomputable section
variable {K : Type*} [Field K] [NumberField K] [Scaling K]

omit [Scaling K] in
private theorem overhead_zero {v : Places K} (h : v ∉ atInfinity K) (c : ℝ) :
    overhead v c = 0 := by
  cases v with
  | inl w => simp [atInfinity] at h
  | inr w => rfl

private theorem sum_overhead (s : Finset (Places K)) (hs : atInfinity K ⊆ s) (c : ℝ) :
    ∑ v ∈ s, Scaled.weight v * overhead v c = c := by
  rw [← Finset.sum_subset hs (fun v _ hv => by rw [overhead_zero hv, mul_zero])]
  have h (v : Places K) (hv : v ∈ atInfinity K) : overhead v c = c := by
    cases v with
    | inl w => rfl
    | inr w => simp [atInfinity] at hv
  rw [Finset.sum_congr rfl (fun v hv => congrArg (Scaled.weight v * ·) (h v hv)),
    ← Finset.sum_mul, Scaled.sum_weight_atInfinity, one_mul]

variable {J : Type} [Fintype J] [DecidableEq J] [Nontrivial J] [IsTotallyComplex K]
    {W : Config ℂ → ℝ} (G : ModularFamily K W) (hw : ∀ C, 0 ≤ W C)
    (hd : ∀ a b, W (Config.pair a b) = dist a b) (hm : G.IsMinimal) (x : J → ℂ)

include hw hd hm

/-- Negative total rate after paying for the checks excludes simultaneous
decompositions of all sufficiently large powers, in the original price units. -/
theorem amplified_exclusion (X : Regular J K) (k n : ℕ) (h : Amplifies G x n X.val k)
    (s : Finset (Places K)) (hs : atInfinity K ⊆ s)
    (hout : ∀ v ∉ s, (Scaled.placesNorm v).norm X.val ≤ 1)
    (δ : ℝ) (hδ : 0 < δ) (a : Places K → ℝ)
    (ha : Fintype.card (Origin J n) * (∑ v ∈ s, Scaled.weight v * a v) + k * logCost J n < 0) :
    ∀ᶠ m : ℕ in atTop, ¬ ∀ v ∈ s, ∃ E Z : (X.val.power m).Index → K,
      (X.val.power m).val = E + Z ∧
      (ofRaw {X.val.power m with val := Z} ≠ 0 →
        G.prices (Config.of x) (ofRaw {X.val.power m with val := Z}) ≤
          m * (G.prices (Config.of x) (ofRaw X.val) - δ)) ∧
      (Scaled.placesNorm v).norm {X.val.power m with val := E} ≤ Real.exp (a v)^m := by
  obtain ⟨Y,hY,hp,ht⟩ := h
  let M := Fintype.card (Origin J n)
  let c := k * logCost J n
  let b v := M * a v + overhead v c
  have hb : ∑ v ∈ s, Scaled.weight v * b v < 0 := by
    simp only [b, mul_add, mul_left_comm (Scaled.weight _) (M:ℝ), Finset.sum_add_distrib,
      ← Finset.mul_sum, sum_overhead s hs]
    exact ha
  let U : Regular (Check J n) K := ⟨Y,(nonzero_iff Y).mp hY⟩
  let y := position' (n := n) x
  have hu (v : Places K) (hv : v ∉ s) : (Scaled.placesNorm v).norm U.val ≤ 1 := by
    have hv' := (ht v).transfer.cost
    rw [overhead_zero (fun hi => hv (hs hi)), Real.exp_zero, one_mul, norm_grid] at hv'
    exact hv'.trans (pow_le_one₀ ((Scaled.placesNorm v).nonneg _) (hout v hv))
  have hex := Square.minimal_price_height G hw hd hm y U s hu (δ/2) (half_pos hδ) b hb
  let L := M * (W (Config.of x) + W (Config.of y)) * Real.log 2
  obtain ⟨r,hr⟩ := exists_nat_gt (L / (δ/2))
  filter_upwards [hex,eventually_ge_atTop r] with m hex hm'
  have hL : L ≤ m * (δ/2) := (div_le_iff₀ (half_pos hδ)).mp (hr.le.trans (Nat.cast_le.mpr hm'))
  intro hsplit
  apply hex
  intro v hv
  obtain ⟨E,Z,hsplit,hZ,hE⟩ := hsplit v hv
  let A := X.val.power m
  let R := grid (cell n) A
  let B := grid (cell n) (A.replace E)
  have htransfer := ((ht v).power (Real.exp_pos _).le m).transfer.congr
    (grid_power (cell n) X.val m) (.refl (Y.power m))
  obtain ⟨F,hrest,hF⟩ := htransfer B.val
  refine ⟨F,(Y.power m).val - F,by abel,?_,?_⟩
  · intro hz
    have hz' : ofRaw (R.rest B.val) ≠ 0 := by
      intro he
      exact hz (le_antisymm ((restricts.mpr hrest).trans_eq he) (bounded.zero _))
    let H := m * G.prices (Config.of x) (ofRaw X.val)
    have hH : G.prices (Config.of x) (ofRaw A) ≤ H := by
      simp only [A, Tensor.power, SpectralFamily.prices, map_pow, Real.log_pow, H]
      exact (mul_left_comm _ _ _).le
    have hgap : ofRaw (A.rest E) ≠ 0 → G.prices (Config.of x) (ofRaw (A.rest E)) ≤ H-m*δ := by
      have he : A.val - E = Z := by rw [hsplit, add_sub_cancel_left]
      simpa only [Raw.rest, he, H, mul_sub] using hZ
    have hy (o : Origin J n) (i : J) : y (cell n o i) = x i + position x o :=
      (position_edge x i o).trans (add_comm _ _)
    have hg := grid_rest_price (cell n) A G hw hd x y (position x) hy E
      (mul_nonneg (Nat.cast_nonneg m) hδ.le) hH hgap hz'
    have mono : MonotoneMap (· ≤ ·) (G.eval (Config.of y)) :=
      fun _ _ hh => G.mono _ _ _ (blocked_of_le hh)
    refine ((mul_le_mul_of_nonneg_left (log_mono _ mono (restricts.mpr hrest)) (hw _)).trans hg).trans ?_
    change M*H - m*δ + L ≤ m*(G.prices (Config.of y) (ofRaw Y) - δ/2)
    change M * G.prices (Config.of x) (ofRaw X.val) ≤ G.prices (Config.of y) (ofRaw Y) at hp
    unfold H
    linarith only [hL,mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg (α := ℝ) m)]
  change (Scaled.placesNorm v).norm ((Y.power m).replace F) ≤ Real.exp (b v)^m
  refine hF.trans ?_
  change Real.exp (overhead v c)^m * (Scaled.placesNorm v).norm B ≤ _
  rw [show B = grid (cell n) (A.replace E) from rfl, norm_grid,
    show b v = overhead v c + M*a v from add_comm _ _, Real.exp_add, Real.exp_nat_mul, mul_pow]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [pow_right_comm]
  exact pow_le_pow_left₀ ((Scaled.placesNorm v).nonneg _) hE M

end
end ZilberPink.Spectrum.Parity

/-!
## The height contribution of exact shared bits

Each shared binary factor adds (log 2)/2 to the threshold of
the height estimate. The size of the lattice box is chosen
first and stays fixed as the power of the tensor increases.
-/

namespace ZilberPink.Spectrum.Parity
noncomputable section
open Tensor Filter
open scoped Topology
variable {J : Type} [Fintype J] [DecidableEq J] [Nontrivial J]
    {K : Type*} [Field K] [NumberField K] [Scaling K] {W : Config ℂ → ℝ}
    (F : ModularFamily K W) (hw : ∀ C, 0 ≤ W C) (hd : ∀ a b, W (Config.pair a b) = dist a b)
    (hm : F.IsMinimal) (x : J → ℂ) (n : ℕ)

omit [Nontrivial J] in
theorem rate_limit :
    Tendsto (fun n => logCost J n / Fintype.card (Origin J n))
      atTop (𝓝 (-(Real.log 2 / 2))) := by
  have hc := card_ratio J
  have h := ((((hc.sub_const 1).const_mul (Fintype.card J : ℝ)).sub hc).mul_const (Real.log 2 / 2))
  simp only [sub_self, mul_zero, zero_sub, neg_mul, one_mul] at h
  refine h.congr' (Eventually.of_forall fun n => ?_)
  have hM : (Fintype.card (Origin J n) : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos (α:=Origin J n)).ne'
  unfold logCost
  field_simp

omit [Nontrivial J] in
theorem exists_size (k : ℕ) {a : ℝ} (ha : a < k * Real.log 2 / 2) :
    ∃ n : ℕ, Fintype.card (Origin J n) * a + k * logCost J n < 0 := by
  have h := ((rate_limit (J:=J)).const_mul (k:ℝ)).const_add a
  have ht : a + k * -(Real.log 2 / 2) < 0 := by linarith only [ha]
  obtain ⟨n, hn⟩ := (h.eventually (gt_mem_nhds ht)).exists
  refine ⟨n,?_⟩
  have hm : 0 < (Fintype.card (Origin J n):ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have he := mul_neg_of_pos_of_neg hm hn
  rw [mul_add, mul_left_comm _ (k:ℝ), mul_div_cancel₀ _ hm.ne'] at he
  exact he

variable [NumberField.IsTotallyComplex K] (X : Regular J K) (k : ℕ)
  (h : Carries X.val k) (s : Finset (Places K))
  (hout : ∀ v ∉ s, (Scaled.placesNorm v).norm X.val ≤ 1)
include hw hd hm h hout

/-- In price units this statement also holds at width zero. -/
theorem label_price_height (δ : ℝ) (hδ : 0 < δ) (a : Places K → ℝ)
    (ha : ∑ v ∈ s, Scaled.weight v * a v < k * Real.log 2 / 2) :
    ∀ᶠ m : ℕ in atTop, ¬ ∀ v ∈ s, ∃ E Z : (X.val.power m).Index → K,
      (X.val.power m).val = E + Z ∧
      (ofRaw {X.val.power m with val := Z} ≠ 0 →
        F.prices (Config.of x) (ofRaw {X.val.power m with val := Z}) ≤
          m * (F.prices (Config.of x) (ofRaw X.val) - δ)) ∧
      (Scaled.placesNorm v).norm {X.val.power m with val := E} ≤ Real.exp (a v)^m := by
  classical
  let s' := s ∪ atInfinity K
  let a' v := if v ∈ s then a v else 0
  have hs : s ⊆ s' := Finset.subset_union_left
  have he : ∑ v ∈ s', Scaled.weight v * a' v = ∑ v ∈ s, Scaled.weight v * a v := calc
    _ = ∑ v ∈ s, Scaled.weight v * a' v :=
      (Finset.sum_subset hs (fun v _ hv => by simp [a',hv])).symm
    _ = _ := Finset.sum_congr rfl fun v hv => by simp [a',hv]
  obtain ⟨n,hn⟩ := exists_size (J:=J) k (he.trans_lt ha)
  have hy := amplify F hw hd hm x n h ((nonzero_iff _).mpr X.property)
  have H := amplified_exclusion F hw hd hm x X k n hy s' Finset.subset_union_right
    (fun v hv => hout v (fun hv' => hv (hs hv'))) δ hδ a' hn
  filter_upwards [H] with m hbad
  intro hb
  apply hbad
  intro v hv
  by_cases hvs : v ∈ s
  · simpa only [a', if_pos hvs] using hb v hvs
  refine ⟨(X.val.power m).val, 0, (add_zero _).symm, ?_, ?_⟩
  · intro hz
    exfalso
    apply hz
    rw [← Tensor.zero, Tensor.eq_iff, Raw.zero_iff]
    exact fun _ => rfl
  change (Scaled.placesNorm v).norm (X.val.power m) ≤ _
  rw [LocalNorm.power, show a' v = 0 from if_neg hvs, Real.exp_zero, one_pow]
  exact pow_le_one₀ ((Scaled.placesNorm v).nonneg _) (hout v hvs)

/-- For positive width, the conclusion is in the normalization
required by the simultaneous product inequality. -/
theorem label_height (hp : 0 < W (Config.of x)) :
    Local.HeightExclusion (F.eval (Config.of x)) Scaled.placesNorm Scaled.weight X s
      (k * Real.log 2 / 2) := by
  intro δ hδ a ha
  let C := Config.of x
  have H := label_price_height F hw hd hm x X k h s hout (W C * δ) (mul_pos hp hδ) a ha
  filter_upwards [H] with m hb
  intro ha'
  apply hb
  intro v hv
  obtain ⟨E,Z,he,hz,hn⟩ := ha' v hv
  refine ⟨E,Z,he,fun hu => ?_,hn⟩
  let B := ofRaw {X.val.power m with val := Z}
  have hh : 1 ≤ F.eval C B := by
    have ht := F.mono C _ _ (OrderKind.modular.of_le (bounded.one hu))
    rwa [map_one] at ht
  have hx := Real.log_le_log (zero_lt_one.trans_le hh) hz
  rw [Real.log_pow,Real.log_exp] at hx
  change W C * Real.log (F.eval C B) ≤ m * (W C * Real.log (F.eval C (ofRaw X.val)) - W C * δ)
  rw [← mul_sub, mul_left_comm]
  exact mul_le_mul_of_nonneg_left hx hp.le

end
end ZilberPink.Spectrum.Parity
