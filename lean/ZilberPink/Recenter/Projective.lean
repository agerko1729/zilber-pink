import ZilberPink.Recenter.Transfer

/-!
# Projective coordinates for periods in ranks two and three
-/

/-!
## A change of normalized frame gives a constant Möbius transformation
-/

namespace ZilberPink.Coordinates.FlagJets.Recenter

open AffinePrincipal Matrix Filter
open scoped Topology
noncomputable section

variable {d : ℕ}

variable {lo hi : Fin 2}

private theorem entry (hl : lo ≠ hi) (A B : Mat 2) (i : Fin 2) :
    (A*B) i hi = A i lo * B lo hi + A i hi * B hi hi := by
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases lo <;> fin_cases hi <;> simp_all [add_comm]

private theorem determinant (hl : lo ≠ hi) (A : Mat 2) (hz : A lo hi = 0) :
    A.det = A lo lo * A hi hi := by
  rw [Matrix.det_fin_two]
  fin_cases lo <;> fin_cases hi <;> simp_all [mul_comm]

variable {p : PrimeChart.Pol d} {x : part p} {V : Variation (model p) 2}
    {C D : Mat 2} {F G : Vec d → Mat 2}

theorem mobius (hf : Normalized V x C F) (hg : Normalized V x D G)
    (h : V.label lo < V.label hi) :
    ∃ a b : ℂ, a ≠ 0 ∧ ∀ᶠ u in 𝓝 0, F u lo hi = a * G u lo hi + b * (F u lo hi * G u lo hi) := by
  have hl : lo ≠ hi := fun e => h.ne (congrArg _ e)
  let A := D⁻¹ * C
  let Q := fun u => (D * G u)⁻¹ * (C * F u)
  have hh : ∀ᶠ u in 𝓝 0, Q u lo hi = 0 ∧ A * F u = G u * Q u := by
    filter_upwards [hf.flags, hg.flags] with u hu hv
    have hd : IsUnit (D*G u).det := by
      rw [det_mul, isUnit_iff_ne_zero]
      exact mul_ne_zero hg.basis hv.1
    have he := (hu.2.2 (V.label hi)).trans (hv.2.2 (V.label hi)).symm
    refine ⟨(mem_step_iff V.label _ hd _ _).mp
      (he.subset (column_mem_step V.label (C*F u) hi)) lo h.not_ge, ?_⟩
    dsimp only [Q, A]
    rw [Matrix.mul_inv_rev, mul_assoc, mul_assoc, mul_nonsing_inv_cancel_left _ _ (isUnit_iff_ne_zero.mpr hv.1)]
  have hz : A lo hi = 0 := by
    simpa only [Q, hf.zero, hg.zero, mul_one] using hh.self_of_nhds.1
  have hd : A.det ≠ 0 := by
    rw [show A = D⁻¹ * C from rfl, det_mul]
    exact mul_ne_zero (D.isUnit_nonsing_inv_det (isUnit_iff_ne_zero.mpr hg.basis)).ne_zero hf.basis
  rw [determinant hl A hz, mul_ne_zero_iff] at hd
  refine ⟨A hi hi / A lo lo, A hi lo / A lo lo, div_ne_zero hd.2 hd.1, ?_⟩
  filter_upwards [hf.flags, hg.flags, hh] with u hu hv hw
  have he (i : Fin 2) : A i lo * F u lo hi + A i hi = G u i hi * Q u hi hi := by
    have heq := congrArg (fun T : Mat 2 => T i hi) hw.2
    simpa only [entry hl, hu.2.1 hi hi le_rfl, one_apply_eq, mul_one, hw.1, mul_zero, zero_add] using heq
  have h₁ := he lo
  have h₂ := he hi
  rw [hv.2.1 hi hi le_rfl, one_apply_eq, one_mul] at h₂
  rw [hz, add_zero, ← h₂] at h₁
  field_simp [hd.1]
  linear_combination h₁

end
end ZilberPink.Coordinates.FlagJets.Recenter

/-!
## Translating a flag germ in a flat marking

At a nearby point the marking changes by a constant matrix.
After adapting the central basis, the transition between the two
lowering frames is multiplication by a constant lowering frame.
-/

namespace ZilberPink.Coordinates.FlagJets.Recenter
open AffinePrincipal Matrix Filter
open scoped Topology
noncomputable section

variable {d r : ℕ} {p : PrimeChart.Pol d} {x : part p} {V : Variation (model p) r}
    {C : Mat r} {F : Vec d → Mat r}

theorem back_shift (x : part p) :
    ∀ᶠ t in 𝓝 0, (back p (shift x t)).val = (back p x).val + t := by
  have h : Continuous (fun t : Vec d => MvPolynomial.eval ((back p x).val + t) p) :=
    p.continuous_eval.comp (continuous_const.add continuous_id)
  have hn : MvPolynomial.eval ((back p x).val + 0) p ≠ 0 := by rw [add_zero]; exact (back p x).property
  filter_upwards [h.continuousAt.eventually_ne hn] with t ht
  rw [shift, dif_pos ht, back_into]

private theorem lower_mul {a : Fin r → ℤ} {A B : Mat r}
    (hA : ∀ i j, a j ≤ a i → A i j = (1 : Mat r) i j)
    (hB : ∀ i j, a j ≤ a i → B i j = (1 : Mat r) i j)
    (i j : Fin r) (hij : a j ≤ a i) : (A * B) i j = (1 : Mat r) i j := by
  rw [← mul_one (1 : Mat r), Matrix.mul_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases h : a k ≤ a i
  · rw [hA i k h]
    by_cases hi : i = k
    · subst k
      rw [hB i j hij]
    simp only [one_apply_ne hi, zero_mul]
  have hj : k ≠ j := by rintro rfl; exact h hij
  rw [hB k j (hij.trans (le_of_lt (lt_of_not_ge h))), one_apply_ne hj, mul_zero, mul_zero]

/-- The frame at the new center uses its native flat marking. -/
theorem translated (hf : Normalized V x C F) :
    ∀ᶠ y in 𝓝 0, ∃ B G, Normalized V (shift x y) B G ∧
      ∀ᶠ t in 𝓝 0, F (y+t) = F y * G t := by
  have hm := (near_iff_shift x _).mp (V.openPatch x x (V.covers x))
  filter_upwards [(back_shift x).eventually_nhds, hf.flags.eventually_nhds, hm] with y hy hF hx
  let z := shift x y
  have h₀ := hF.self_of_nhds
  let e := V.transition (V.covers z) hx
  let D := e.l * C
  have hd : D.det ≠ 0 := by rw [show D = e.l*C from rfl, det_mul]; exact mul_ne_zero e.det_left_ne_zero hf.basis
  have ht : Tendsto (fun t : Vec d => y+t) (𝓝 0) (𝓝 y) := by simpa using (continuous_const_add y).tendsto 0
  have hh : ∀ᶠ t in 𝓝 0, shift x (y+t) = shift z t := by
    filter_upwards [ht.eventually hy, back_shift z] with t hu hv
    have h : back p (shift x (y+t)) = back p (shift z t) :=
      Subtype.ext (by rw [hu, hv, show (back p z).val = _ from hy.self_of_nhds, add_assoc])
    simpa only [into_back] using congrArg (into p) h
  have hpatch := (V.openPatch z z (V.covers z)).and
    ((V.openPatch x z hx).and (V.locallyConstant z x z (V.covers z) hx))
  have hs : ∀ᶠ t in 𝓝 0, ∀ q, step V.label (D * F (y+t)) q = step V.label (V.H z (shift z t)) q := by
    filter_upwards [ht.eventually hF, hh, (near_iff_shift z _).mp hpatch] with t hu hv hw q
    have he : (V.transition hw.1 hw.2.1).l = e.l := congrArg (fun A => A.map (Int.castRingHom ℂ)) hw.2.2
    rw [show D = e.l*C from rfl, mul_assoc,
      show step V.label (e.l * (C * F (y+t))) q = e.l.mulVec '' step V.label (C * F (y+t)) q
        from columnSpace_mul .., hu.2.2, hv, ← he]
    exact V.transition_step hw.1 hw.2.1 q
  obtain ⟨G, hG⟩ := exists_normalized V z (C := D * F y)
    (by rw [det_mul]; exact mul_ne_zero hd h₀.1) (by simpa only [add_zero, shift_zero] using hs.self_of_nhds)
  refine ⟨_, G, hG, ?_⟩
  filter_upwards [ht.eventually hF, hs, hG.flags] with t hu hv hw
  refine LowerGauge.eq_of_lower_step_eq hd hu.1 (by rw [det_mul]; exact mul_ne_zero h₀.1 hw.1)
    hu.2.1 (lower_mul h₀.2.1 hw.2.1) fun q => ?_
  rw [← mul_assoc, hw.2.2, hv]

variable {U : Variation (model p) 2} {B : Mat 2} {G : Vec d → Mat 2} {lo hi : Fin 2}

/-- In rank two translating the center subtracts a scalar.
Every other adapted basis differs by a fractional linear change. -/
theorem translated_mobius (hg : Normalized U x B G) (hl : U.label lo < U.label hi) :
    ∀ᶠ y in 𝓝 0, ∀ D H, Normalized U (shift x y) D H →
      ∃ T : Mat 2, T.det ≠ 0 ∧ ∀ᶠ t in 𝓝 0, T 0 0 * G (y+t) lo hi + T 0 1 =
        H t lo hi * (T 1 0 * G (y+t) lo hi + T 1 1) := by
  have hd : lo ≠ hi := fun e => hl.ne (congrArg _ e)
  have hmul (A S : Mat 2) : (A*S) lo hi = A lo lo * S lo hi + A lo hi * S hi hi := by
    fin_cases lo <;> fin_cases hi <;> simp_all [Matrix.mul_apply, Fin.sum_univ_two, add_comm]
  filter_upwards [hg.flags, translated hg] with y hy hh D H hH
  obtain ⟨A, F, hF, he⟩ := hh
  obtain ⟨a, b, ha, hm⟩ := mobius hF hH hl
  let c := G y lo hi
  let T : Mat 2 := !![1, -c; b, a-b*c]
  have ht : T.det = a := by simp [T, Matrix.det_fin_two]; ring
  refine ⟨T, ht.symm ▸ ha, ?_⟩
  filter_upwards [hF.flags, he, hm] with t h₁ h₂ h₃
  have hs : G (y+t) lo hi = F t lo hi + c := by
    rw [h₂, hmul, hy.2.1 lo lo le_rfl, h₁.2.1 hi hi le_rfl, one_apply_eq, one_apply_eq, one_mul, mul_one]
  change 1 * G (y+t) lo hi + -c = H t lo hi * (b * G (y+t) lo hi + (a-b*c))
  rw [hs]
  linear_combination h₃

end
end ZilberPink.Coordinates.FlagJets.Recenter

/-!
## Projective comparisons at a variable center

For each nearby point, allow a separate projective change of
coordinate on each side of the Taylor comparison. Only field
automorphisms fixing the absolute coordinates of that point enter.
-/

namespace ZilberPink.Coordinates.FlagJets.Recenter
open AffinePrincipal Matrix Filter
open scoped Topology
noncomputable section

variable {d : ℕ}

/-- A fractional linear change of a scalar germ. -/
def Reframes (f g : Vec d → ℂ) : Prop :=
  AnalyticAt ℂ g 0 ∧ ∃ T : Mat 2, T.det ≠ 0 ∧
    ∀ᶠ z in 𝓝 0, T 0 0 * f z + T 0 1 = g z * (T 1 0 * f z + T 1 1)

/-- Conjugate Taylor data in two projective frames of the same germ. -/
def Projective (x : Vec d) (f : Vec d → ℂ) : Prop :=
  ∀ᶠ y in 𝓝 0, ∀ σ : ArithmeticAut, σ ∘ (x + y) = x + y →
    ∃ g h : Vec d → ℂ, Reframes (fun t => f (y+t)) g ∧ Reframes (fun t => f (y+t)) h ∧
      ∀ (v : Vec d) (k : ℕ), σ (iteratedDeriv k (fun t : ℂ => g (t • v)) 0) =
        iteratedDeriv k (fun t : ℂ => h (t • (σ ∘ v))) 0

variable {p : PrimeChart.Pol d} {x : part p} {V : Variation (model p) 2}
  {C : Mat 2} {F : Vec d → Mat 2} {lo hi : Fin 2}

theorem projective_two (h : Compares V) (hF : Normalized V x C F) (hl : V.label lo < V.label hi) :
    Projective (back p x).val (fun t => F t lo hi) := by
  filter_upwards [back_shift x, translated_mobius hF hl] with y hy hm σ hσ
  let z := shift x y
  have he : (back p z).val = σ ∘ (back p z).val := by rw [show (back p z).val = _ from hy, hσ]
  obtain ⟨E, _, hE⟩ := h σ z z he
  obtain ⟨G, hG⟩ := exists_normalized V z (V.polarized z z (V.covers z)).basis (fun _ => rfl)
  obtain ⟨H, hH, hj⟩ := hE _ G hG
  exact ⟨fun t => G t lo hi, fun t => H t lo hi,
    ⟨hG.analytic lo hi, hm _ _ hG⟩, ⟨hH.analytic lo hi, hm _ _ hH⟩, fun v k => hj v lo hi k⟩

end
end ZilberPink.Coordinates.FlagJets.Recenter

/-!
## Projective comparisons on a rank-three conic

The scalar coordinate of a normalized highest line with entries
(f², f, 1) transforms by a Möbius map. Comparison of directional
jets preserves the conic equation even without a polarization
comparison.
-/

namespace ZilberPink.Coordinates.FlagJets.Recenter

open AffinePrincipal Matrix Filter
open scoped Topology
noncomputable section

variable {d : ℕ} {p : PrimeChart.Pol d} {x : part p} {V : Variation (model p) 3}
    {C D : Mat 3} {F G : Vec d → Mat 3} {lo mid hi : Fin 3}

theorem triple_sum (hl : V.label lo < V.label mid) (hh : V.label mid < V.label hi)
    (f : Fin 3 → ℂ) : ∑ i, f i = f lo + f mid + f hi := by
  have h₁ : lo ≠ mid := fun e => hl.ne (congrArg _ e)
  have h₂ : lo ≠ hi := fun e => (hl.trans hh).ne (congrArg _ e)
  have h₃ : mid ≠ hi := fun e => hh.ne (congrArg _ e)
  have he : {lo, mid, hi} = Finset.univ :=
    Finset.eq_univ_of_card _ (by simp [h₁, h₂, h₃])
  rw [← he]
  simp [h₁, h₂, h₃, add_assoc]

private theorem upper {i j : Fin 3} (hf : Normalized V x C F) (hg : Normalized V x D G)
    (hl : V.label i < V.label j) : (D⁻¹ * C) i j = 0 := by
  have he := (hf.flags.self_of_nhds.2.2 (V.label j)).trans (hg.flags.self_of_nhds.2.2 _).symm
  rw [hf.zero, hg.zero, mul_one, mul_one] at he
  exact (mem_step_iff V.label D (isUnit_iff_ne_zero.mpr hg.basis) _ _).mp
    (he.subset (column_mem_step V.label C j)) i hl.not_ge

private theorem mobius_conic (hf : Normalized V x C F) (hg : Normalized V x D G)
    (hl : V.label lo < V.label mid) (hh : V.label mid < V.label hi)
    (he : ∀ᶠ t in 𝓝 0, F t lo hi = (F t mid hi)^2)
    (he' : ∀ᶠ t in 𝓝 0, G t lo hi = (G t mid hi)^2) :
    ∃ a b c : ℂ, a ≠ 0 ∧ c ≠ 0 ∧
      ∀ᶠ t in 𝓝 0, a * F t mid hi = G t mid hi * (b * F t mid hi + c) := by
  let A := D⁻¹ * C
  let B := C⁻¹ * D
  have hAB : A * B = 1 := by
    dsimp only [A, B]
    rw [mul_assoc, mul_nonsing_inv_cancel_left _ _ (isUnit_iff_ne_zero.mpr hf.basis),
      nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hg.basis)]
  have hdiag (i : Fin 3) : A i lo * B lo i + A i mid * B mid i + A i hi * B hi i = 1 := by
    simpa only [Matrix.mul_apply, triple_sum hl hh, one_apply_eq] using congrArg (fun T : Mat 3 => T i i) hAB
  have h₁ : A lo mid = 0 := upper hf hg hl
  have h₂ : A mid hi = 0 := upper hf hg hh
  have h₃ : A lo hi = 0 := upper hf hg (hl.trans hh)
  have hlo : A lo lo ≠ 0 := by
    intro h
    simpa [h, h₁, h₃] using hdiag lo
  have hmi : A mid mid ≠ 0 := by
    intro h
    simpa [h, h₂, show B lo mid = 0 from upper hg hf hl] using hdiag mid
  have hhi : A hi hi ≠ 0 := by
    intro h
    simpa [h, show B lo hi = 0 from upper hg hf (hl.trans hh),
      show B mid hi = 0 from upper hg hf hh] using hdiag hi
  refine ⟨A lo lo, A mid lo, A mid mid, hlo, hmi, ?_⟩
  filter_upwards [hf.flags, hg.flags, he, he'] with t hu hv heF heG
  let Q := (D*G t)⁻¹ * (C*F t)
  have hQ (i) (hle : V.label i < V.label hi) : Q i hi = 0 := by
    have hd : IsUnit (D*G t).det := by rw [det_mul, isUnit_iff_ne_zero]; exact mul_ne_zero hg.basis hv.1
    have hs := (hu.2.2 (V.label hi)).trans (hv.2.2 (V.label hi)).symm
    exact (mem_step_iff V.label _ hd _ _).mp (hs.subset (column_mem_step V.label (C*F t) hi)) i hle.not_ge
  have ht : A * F t = G t * Q := by
    dsimp only [Q, A]
    rw [Matrix.mul_inv_rev, mul_assoc, mul_assoc, mul_nonsing_inv_cancel_left _ _ (isUnit_iff_ne_zero.mpr hv.1)]
  have hs (i : Fin 3) : A i lo * (F t mid hi)^2 + A i mid * F t mid hi + A i hi = G t i hi * Q hi hi := by
    have h := congrArg (fun T : Mat 3 => T i hi) ht
    simpa only [Matrix.mul_apply, triple_sum hl hh, hu.2.1 hi hi le_rfl, one_apply_eq,
      heF, hQ lo (hl.trans hh), hQ mid hh, mul_one, mul_zero, zero_add] using h
  have ho := hs lo
  have hm := hs mid
  rw [h₁, h₃, heG] at ho
  rw [h₂] at hm
  by_cases hz : F t mid hi = 0
  · have hn : Q hi hi ≠ 0 := by
      intro e
      exact hhi (by simpa [hz, e] using hs hi)
    have h : G t mid hi = 0 := by simpa [hz, hn] using hm.symm
    simp [hz, h]
  apply mul_left_cancel₀ hz
  linear_combination ho - G t mid hi * hm

open OrbitDescent.Jet in
private theorem conjugate_square (σ : ArithmeticAut) (hf : Normalized V x C F) (hg : Normalized V x D G)
    (hj : ∀ v i j k, σ (rayJet F v i j k) = rayJet G (σ ∘ v) i j k)
    (he : ∀ᶠ t in 𝓝 0, F t lo hi = (F t mid hi)^2) :
    ∀ᶠ t in 𝓝 0, G t lo hi = (G t mid hi)^2 := by
  let H := fun t => G t lo hi - G t mid hi * G t mid hi
  have hH : AnalyticAt ℂ H 0 := (hg.analytic lo hi).sub ((hg.analytic mid hi).mul (hg.analytic mid hi))
  suffices h : ∀ᶠ t in 𝓝 0, H t = 0 by simpa only [H, sub_eq_zero, pow_two] using h
  refine germ_of_directions hH fun v hv => ?_
  have ht := along_analytic hH v
  apply analyticOrderAt_eq_top.mp
  by_contra hn
  obtain ⟨n, hn⟩ := ENat.exists_nat_gt hn
  apply hn.not_ge
  refine (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero ht).mpr fun i _ => ?_
  have hm := hj v
  rw [show σ ∘ v = v from funext fun j => σ.fix (hv j)] at hm
  let f := fun i (t : ℂ) => F (t • v) i hi
  let g := fun i (t : ℂ) => G (t • v) i hi
  have hF (j) : AnalyticAt ℂ (f j) 0 := along_analytic (hf.analytic j hi) v
  have hG (j) : AnalyticAt ℂ (g j) 0 := along_analytic (hg.analytic j hi) v
  have hd (j k) : σ (iteratedDeriv k (f j) 0) = iteratedDeriv k (g j) 0 := hm j hi k
  have he' : f lo =ᶠ[𝓝 0] fun t => f mid t * f mid t :=
    ((along_tendsto v).eventually he).mono fun t h => h.trans (pow_two _)
  change iteratedDeriv i (fun t => g lo t - g mid t * g mid t) 0 = 0
  rw [iteratedDeriv_fun_sub (hG lo).contDiffAt ((hG mid).fun_mul (hG mid)).contDiffAt, sub_eq_zero,
    ← hd lo, he'.iteratedDeriv_eq,
    iteratedDeriv_fun_mul (hF mid).contDiffAt (hF mid).contDiffAt,
    iteratedDeriv_fun_mul (hG mid).contDiffAt (hG mid).contDiffAt]
  simp only [map_sum, map_mul, map_natCast, hd]

theorem projective_conic (hV : Compares V) (hf : Normalized V x C F)
    (hl : V.label lo < V.label mid) (hh : V.label mid < V.label hi)
    (he : ∀ᶠ t in 𝓝 0, F t lo mid = 2 * F t mid hi ∧ F t lo hi = (F t mid hi)^2) :
    Projective (back p x).val (fun t => F t mid hi) := by
  filter_upwards [back_shift x, translated hf, hf.flags, he.eventually_nhds] with y hy hf' hfy hmy σ hσ
  obtain ⟨B, G, hg, he'⟩ := hf'
  let z := shift x y
  have hz : (back p z).val = σ ∘ (back p z).val := by rw [show (back p z).val = _ from hy, hσ]
  obtain ⟨E, _, hE⟩ := hV σ z z hz
  obtain ⟨H, hH, hj⟩ := hE B G hg
  have ht : Tendsto (fun t : Vec d => y+t) (𝓝 0) (𝓝 y) := by simpa using (continuous_const_add y).tendsto 0
  let b := F y mid hi
  have hm : ∀ᶠ t in 𝓝 0, F (y+t) mid hi = G t mid hi + b ∧ G t lo hi = (G t mid hi)^2 := by
    filter_upwards [he', hg.flags, ht.eventually hmy] with t h₁ h₂ h₃
    have hne : mid ≠ lo := fun e => hl.ne' (congrArg _ e)
    have hs : F (y+t) mid hi = G t mid hi + b := by
      rw [h₁, Matrix.mul_apply, triple_sum hl hh, hfy.2.1 mid lo hl.le, one_apply_ne hne,
        hfy.2.1 mid mid le_rfl, h₂.2.1 hi hi le_rfl, one_apply_eq, one_apply_eq, zero_mul, zero_add, one_mul, mul_one]
    refine ⟨hs, ?_⟩
    have hu := h₃.2
    rw [hs, h₁, Matrix.mul_apply, triple_sum hl hh, hfy.2.1 lo lo le_rfl, h₂.2.1 hi hi le_rfl,
      one_apply_eq, one_apply_eq, one_mul, mul_one, hmy.self_of_nhds.1, hmy.self_of_nhds.2] at hu
    unfold b at hu
    linear_combination hu
  have hs := hm.mono fun _ h => h.2
  obtain ⟨a, c, e, ha, he, hc⟩ := mobius_conic hg hH hl hh hs (conjugate_square σ hg hH hj hs)
  refine ⟨fun t => G t mid hi, fun t => H t mid hi, ?_, ?_, fun v k => hj v mid hi k⟩
  · refine ⟨hg.analytic mid hi, !![1, -b; 0, 1], by simp [det_fin_two], ?_⟩
    filter_upwards [hm] with t hs
    simp [hs.1]
  refine ⟨hH.analytic mid hi, !![a, -a*b; c, e-c*b], ?_, ?_⟩
  · have hd : (!![a, -a*b; c, e-c*b] : Mat 2).det = a*e := by simp [det_fin_two]; ring
    rw [hd]
    exact mul_ne_zero ha he
  filter_upwards [hm, hc] with t hs ht
  change a * F (y+t) mid hi + -a*b = H t mid hi * (c * F (y+t) mid hi + (e-c*b))
  rw [hs.1]
  linear_combination ht

end
end ZilberPink.Coordinates.FlagJets.Recenter

/-!
## A normalized conic in the flat marking

The middle column and the two extreme columns have a nonsingular
polarization matrix. Rescaling just the lowest column gives the
highest line the coordinates (f², f, 1).
-/

namespace ZilberPink.Coordinates.FlagJets.Recenter

open AffinePrincipal Matrix Filter
open scoped Topology
noncomputable section

variable {d : ℕ} {p : PrimeChart.Pol d} {lo mid hi : Fin 3}

theorem indices_of_lt (hp : p ≠ 0) (V : Variation (obj p hp).M 3)
    {i j : Fin 3} (he : V.label j < V.label i) :
    ∃ i j k, V.label i < V.label j ∧ V.label j < V.label k := by
  obtain ⟨x⟩ := (inferInstance : Nonempty (obj p hp).X)
  have h := V.polarized x x (V.covers x)
  obtain ⟨τ, hτ⟩ := JointCusp.StepFrame.complementary V.label h
  have hs := Equiv.sum_comp τ V.label
  simp only [hτ, Fin.sum_univ_three] at hs
  obtain ⟨m, hw⟩ : ∃ m, 2 * V.label m = V.weight := by
    obtain ⟨k, hk⟩ := h.exists_complement 0
    fin_cases k
    · exact ⟨0, by change V.label 0 + V.label 0 = _ at hk; omega⟩
    · exact ⟨2, by change V.label 0 + V.label 1 = _ at hk; omega⟩
    exact ⟨1, by change V.label 0 + V.label 2 = _ at hk; omega⟩
  by_cases ha : V.label m < V.label i
  · obtain ⟨k, hk⟩ := h.exists_complement i
    exact ⟨k, m, i, by omega, ha⟩
  obtain ⟨k, hk⟩ := h.exists_complement j
  exact ⟨j, m, k, by omega, by omega⟩

theorem moving_indices (hp : p ≠ 0) (V : Variation (obj p hp).M 3)
    (hm : 0 < V.data.p (whole (obj p hp).X)) :
    ∃ i j k, V.label i < V.label j ∧ V.label j < V.label k := by
  obtain ⟨i, j, he⟩ := V.adjacent_of_positive_period hm
  exact indices_of_lt hp V (i := i) (j := j) (by omega)

variable {w : ℤ} {a : Fin 3 → ℤ} {Q : Matrix (Fin 3) (Fin 3) ℚ} {B C : Mat 3}

private theorem gram_mul (Q : Matrix (Fin 3) (Fin 3) ℚ) (B S : Mat 3) :
    gram Q (B*S) = S.transpose * gram Q B * S := by simp only [gram, transpose_mul, mul_assoc]

private theorem high (h : Polarized w a Q B) (hf : ∀ q, step a C q = step a B q)
    {i j : Fin 3} (hij : w < a i + a j) : gram Q C i j = 0 := by
  let S := B⁻¹ * C
  have hs (i j) (ht : a i < a j) : S i j = 0 :=
    (mem_step_iff a B (isUnit_iff_ne_zero.mpr h.basis) _ _).mp
      ((hf _).subset (column_mem_step a C j)) i ht.not_ge
  have he : B*S = C := mul_nonsing_inv_cancel_left _ _ (isUnit_iff_ne_zero.mpr h.basis)
  rw [← he, gram_mul, Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k _
  by_cases hk : a k < a j
  · rw [hs k j hk, mul_zero]
  rw [Matrix.mul_apply, Finset.sum_eq_zero, zero_mul]
  intro l _
  by_cases hl : a l < a i
  · rw [transpose_apply, hs l i hl, zero_mul]
  rw [gram_zero h (by omega : a l + a k ≠ w), mul_zero]

private theorem scaled_basis (h : Polarized w a Q B)
    (hl : a lo < a mid) (hh : a mid < a hi) :
    ∃ C : Mat 3, C.det ≠ 0 ∧ (∀ q, step a C q = step a B q) ∧
      ∃ z : ℂ, z ≠ 0 ∧ a lo + a hi = w ∧ a mid + a mid = w ∧
        gram Q C lo hi = z ∧ gram Q C hi lo = z ∧ gram Q C mid mid = -2*z ∧
        ∀ i j, a i + a j ≠ w → gram Q C i j = 0 := by
  have h₁ : lo ≠ mid := fun e => hl.ne (congrArg _ e)
  have h₂ : lo ≠ hi := fun e => (hl.trans hh).ne (congrArg _ e)
  have h₃ : mid ≠ hi := fun e => hh.ne (congrArg _ e)
  have hall (i : Fin 3) : i = lo ∨ i = mid ∨ i = hi := by omega
  have hc (i) : a i + a lo = w ∨ a i + a mid = w ∨ a i + a hi = w := by
    obtain ⟨j, hj⟩ := h.exists_complement i
    rcases hall j with rfl|rfl|rfl <;> omega
  have hw : a lo + a hi = w ∧ a mid + a mid = w := by
    have := hc lo
    have := hc mid
    have := hc hi
    omega
  have hd : (gram Q B).det ≠ 0 := by
    rw [gram, det_mul, det_mul, det_transpose]
    exact mul_ne_zero (mul_ne_zero h.basis h.form_unit.ne_zero) h.basis
  let s := gram Q B lo hi
  let t := gram Q B mid mid
  have hs : s ≠ 0 := by
    intro hz
    apply hd (det_eq_zero_of_row_eq_zero lo ?_)
    intro j
    rcases hall j with rfl|rfl|rfl <;> first | exact hz | exact gram_zero h (by omega)
  have ht : t ≠ 0 := by
    intro hz
    apply hd (det_eq_zero_of_row_eq_zero mid ?_)
    intro j
    rcases hall j with rfl|rfl|rfl <;> first | exact hz | exact gram_zero h (by omega)
  have hs' : gram Q B hi lo = s := by
    have hu : (Q.map (algebraMap ℚ ℂ)).transpose = Q.map (algebraMap ℚ ℂ) :=
      congrArg (fun Q => Q.map (algebraMap ℚ ℂ)) h.symmetric_three
    have hv : (gram Q B).transpose = gram Q B := by simp only [gram, transpose_mul, transpose_transpose, hu, mul_assoc]
    exact congrArg (fun A : Mat 3 => A lo hi) hv
  let z := -t/2
  have hz : z ≠ 0 := div_ne_zero (neg_ne_zero.mpr ht) (by norm_num)
  let u := fun i => if i = lo then z / s else 1
  let C := B * diagonal u
  have hn : C.det ≠ 0 := by
    rw [show C = B * diagonal u from rfl, det_mul, det_diagonal]
    refine mul_ne_zero h.basis (Finset.prod_ne_zero_iff.mpr fun i _ => ?_)
    unfold u
    split <;> first | exact div_ne_zero hz hs | exact one_ne_zero
  have he (i j : Fin 3) : gram Q C i j = u i * gram Q B i j * u j := by
    rw [show C = B * diagonal u from rfl, gram_mul, diagonal_transpose, mul_diagonal, diagonal_mul]
  refine ⟨C, hn, ?_, z, hz, hw.1, hw.2, ?_, ?_, ?_, fun i j h' => by rw [he, gram_zero h h', mul_zero, zero_mul]⟩
  · have ha : flagMatch a B C = 0 := by
      funext ⟨i, j⟩
      change (if a i < a j then (B.adjugate * C) i j else 0) = 0
      split_ifs with hh
      · have hi : i ≠ j := fun e => hh.ne (congrArg _ e)
        simp only [C, ← mul_assoc, adjugate_mul, mul_diagonal, Matrix.smul_apply, one_apply_ne hi, smul_zero, zero_mul]
      · rfl
    exact fun q => ((flagMatch_eq_zero _ h.basis hn).mp ha q).symm
  · rw [he, show gram Q B lo hi = s from rfl]
    simp [u, h₂.symm, hs]
  · rw [he, hs']
    simp [u, h₂.symm]
    rw [mul_comm, div_mul_cancel₀ _ hs]
  · rw [he, show gram Q B mid mid = t from rfl]
    simp only [u, if_neg h₁.symm, one_mul, mul_one, z]
    ring

/-- The symmetric form in the coordinates `(f², f, 1)`. -/
def conicForm : Mat 3 := !![0, 0, 1; 0, -2, 0; 1, 0, 0]

theorem normalized_conic_with_gram (V : Variation (model p) 3) (x : part p)
    (hl : V.label lo < V.label mid) (hh : V.label mid < V.label hi) :
    ∃ C F, Normalized V x C F ∧
      (∃ z : ℂ, z ≠ 0 ∧ ∀ e : Fin 3 ≃ Fin 3, e lo = 0 → e mid = 1 → e hi = 2 →
        gram (V.Q x) C = z • conicForm.submatrix e e) ∧
      ∀ᶠ t in 𝓝 0, F t lo mid = 2 * F t mid hi ∧ F t lo hi = (F t mid hi)^2 := by
  obtain ⟨C, hC, hc, z, hz, hw, hw', hlh, hhl, hmm, h₀⟩ := scaled_basis (V.polarized x x (V.covers x)) hl hh
  obtain ⟨F, hF⟩ := exists_normalized V x hC hc
  refine ⟨C, F, hF, ⟨z, hz, ?_⟩, ?_⟩
  · intro e he he' he''
    have hall (i : Fin 3) : i = lo ∨ i = mid ∨ i = hi := by
      have : e i = 0 ∨ e i = 1 ∨ e i = 2 := by omega
      simpa only [← he, ← he', ← he'', e.injective.eq_iff] using this
    ext i j
    rcases hall i with h | h | h <;> rcases hall j with h' | h' | h' <;>
      simp [h, h', he, he', he'', conicForm, hlh, hhl, hmm, h₀ lo lo (by omega),
        h₀ lo mid (by omega), h₀ mid lo (by omega), h₀ mid hi (by omega),
        h₀ hi mid (by omega), h₀ hi hi (by omega), mul_comm]
  filter_upwards [hF.flags, (near_iff_shift x _).mp (V.openPatch x x (V.covers x))] with t ht hx
  have hG := V.polarized x _ hx
  have hm : hi ≠ mid := fun e => hh.ne' (congrArg _ e)
  have he (i : Fin 3) (hi' : V.weight < V.label hi + V.label i) :
      F t lo i - 2 * F t mid hi * F t mid i + F t lo hi * F t hi i = 0 := by
    have ha := high hG ht.2.2 hi'
    rw [gram_mul] at ha
    simp only [Matrix.mul_apply, triple_sum hl hh, transpose_apply, ht.2.1 hi hi le_rfl, one_apply_eq,
      hlh, hhl, hmm, h₀ lo lo (by omega), h₀ lo mid (by omega), h₀ mid lo (by omega),
      h₀ mid hi (by omega), h₀ hi mid (by omega), h₀ hi hi (by omega)] at ha
    apply mul_left_cancel₀ hz
    linear_combination ha
  have h₁ := he mid (by omega)
  have h₂ := he hi (by omega)
  rw [ht.2.1 mid mid le_rfl, ht.2.1 hi mid hh.le, one_apply_eq, one_apply_ne hm] at h₁
  rw [ht.2.1 hi hi le_rfl, one_apply_eq] at h₂
  constructor
  · linear_combination h₁
  · linear_combination (1/2:ℂ) * h₂

theorem normalized_conic (V : Variation (model p) 3) (x : part p)
    (hl : V.label lo < V.label mid) (hh : V.label mid < V.label hi) :
    ∃ C F, Normalized V x C F ∧
      ∀ᶠ t in 𝓝 0, F t lo mid = 2 * F t mid hi ∧ F t lo hi = (F t mid hi)^2 := by
  obtain ⟨C, F, hF, _, he⟩ := normalized_conic_with_gram V x hl hh
  exact ⟨C, F, hF, he⟩

end
end ZilberPink.Coordinates.FlagJets.Recenter
