import ZilberPink.BoxHilbertCost

/-!
# Simultaneous returns with arbitrary positive excess in the exponent

The cost exponent is strictly greater than the radius exponent.
The theorem does not give the strict saving at the same scale
required of a fine return.
-/

namespace ZilberPink.Precision.Locus.MaximalSystem

open Coordinates Filter Metric Separation DiskMoments DiskMoments.FieldCover
open scoped Topology
noncomputable section

variable {n q a : ℕ} {L : Ultrafilter ℕ} {u : ℕ → ℕ} {g κ : ℝ} {x : ℕ → Vec n}

private theorem box_margin {δ η : ℝ} (hk : 0 < κ) (hd : 0 < δ) (he : κ + 5*δ ≤ η) :
    ∀ᶠ v : ℝ in atTop, ∀ c d e : ℕ, (c:ℝ) ≤ v^δ → (d:ℝ) ≤ v^δ → (e:ℝ) ≤ v^δ →
      ((d:ℝ)*(5*fineBits (v^κ)+14)+v^δ)*e*c ≤ v^η := by
  filter_upwards [eventually_ge_atTop (1:ℝ),(tendsto_rpow_atTop hk).eventually (fineBits_cost (div_pos hd hk)),
    (tendsto_rpow_atTop hd).eventually (eventually_ge_atTop 8)] with v hv hm he' c d e hc hd' he''
  have hp : 0 < v := zero_lt_one.trans_le hv
  rw [← Real.rpow_mul hp.le,show κ*(1+δ/κ) = κ + δ by field_simp] at hm
  let m := (fineBits (v^κ):ℝ)
  have hm' : 5*m+15 ≤ 8 * v^(κ+δ) := by linarith [show 0 ≤ m from Nat.cast_nonneg _]
  calc
    _ ≤ (v^δ*(5*m+14)+v^δ)*v^δ*v^δ := by gcongr
    _ = v^δ*v^δ*v^δ*(5*m+15) := by ring
    _ ≤ v^δ*v^δ*v^δ*(8*v^(κ+δ)) := by gcongr
    _ ≤ v^δ*v^δ*v^δ*(v^δ*v^(κ+δ)) := by gcongr
    _ = v^(κ + 5*δ) := by
      rw [show κ + 5*δ = (δ+δ+δ)+(δ+(κ+δ)) by ring]
      simp only [Real.rpow_add hp]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hv he

theorem box_returns (N : MaximalSystem L u x) {j : Fin (dimension N.s) ↪ Fin n}
    (hu : 0 ≤ g ∧ Tendsto u (L : Filter ℕ) atTop) (hm : ∀ i, Moderate L u g (fun a => x a i))
    (hj : IndependentResidue L u g (fun a => x a ∘ j)) (hκ : g < κ) {η : ℝ} (hη : κ < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ D : ℕ → ℕ, Subpower L D u ∧ ∀ᶠ a in (L : Filter ℕ),
      ∃ (J : CoeffField) (_ : NumberField J), Gaussian.field ≤ J ∧ Module.finrank ℚ J ≤ D a ∧
      (D a:ℝ) ≤ fineScale u δ a ∧
      ∀ (F : N.FineSheet a j (fineRadius u κ a)) (q : ℕ) (E : CoeffField) [NumberField E],
        J ≤ E → (Module.finrank ℚ E:ℝ) ≤ fineScale u δ a →
        ∀ (p : BoxHilbert.Poly E (dimension N.s)), p ≠ 0 →
          let U := ball (x a ∘ j) (fineRadius u κ a) ∩ BoxHilbert.avoids p
          ∀ (ι : Type) (T : ι → Set (Vec q)) (π : Fin n → Fin q) (P : PrimeChart.Spec q) (b : ℕ),
            F.Sheets E P π U T b → ∀ i₀, F.DiskSaving E T π U b (fineScale u δ a) (fineScale u η a) i₀ := by
  let δ := (η-κ)/5
  have hδ : 0 < δ := div_pos (sub_pos.mpr hη) (by norm_num)
  have hp := hu.1.trans_lt hκ
  have hv : Tendsto (fun a => (u a:ℝ)) (L : Filter ℕ) atTop := tendsto_natCast_atTop_atTop.comp hu.2
  have he : κ + 5*δ ≤ η := by unfold δ; linarith
  obtain ⟨D,hD,hdeg⟩ := N.exists_fiberSupport hu hm hj hκ
  obtain ⟨c,hc,hl⟩ := N.exists_relativeLift hu hm hj hκ
  refine ⟨δ,hδ,D,hD,?_⟩
  filter_upwards [hdeg,hl,(subpower_iff_rpow hu.2).mp hD δ hδ,(subpower_iff_rpow hu.2).mp hc δ hδ,
    (tendsto_fineScale hu.2 hp).eventually fineBits_accuracy,eventually_all.mpr (fun i => hm i κ hκ),
    hv.eventually (box_margin hp hδ he)] with a hdeg hl hD hc hb hm he
  obtain ⟨J,hJ,hG,hJ',hdeg⟩ := hdeg
  refine ⟨J,hJ,hG,hJ',hD,fun F q E _ hE hE' p hp => ?_⟩
  dsimp only
  intro ι T π P b hs i₀
  exact hs.cost (hG.trans hE) hp hb.1 (fun i => (add_le_add_left (hm (j i)) 1).trans hb.2)
    (hdeg E hE) hl (Real.rpow_nonneg (Nat.cast_nonneg _) _) (he _ _ _ hD hc hE') i₀

end
end ZilberPink.Precision.Locus.MaximalSystem
