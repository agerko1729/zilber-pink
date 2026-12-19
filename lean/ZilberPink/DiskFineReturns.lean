import ZilberPink.DiskFineRealization

/-!
# A single specialization with strict savings on every listed sheet

The only arithmetic approximation input concerns heights of finite tuples
on the affine coordinate ring. The exponents and the field supporting
the base equations are fixed before choosing the finite cover.
-/

namespace ZilberPink.Precision.Locus.MaximalSystem

open Coordinates Filter Metric Separation DiskMoments DiskMoments.FieldCover
open scoped Topology
noncomputable section

variable {n q a : ℕ} {L : Ultrafilter ℕ} {u : ℕ → ℕ} {g κ : ℝ} {x : ℕ → Vec n}

theorem disk_returns_of_heightSampling (N : MaximalSystem L u x) {j : Fin (dimension N.s) ↪ Fin n}
    (hu : 0 ≤ g ∧ Tendsto u (L : Filter ℕ) atTop) (hm : ∀ i, Moderate L u g (fun a => x a i))
    (hj : IndependentResidue L u g (fun a => x a ∘ j)) (hκ : g < κ) :
    ∃ ε δ : ℝ, 0 < ε ∧ 0 < δ ∧ ∃ D : ℕ → ℕ, Subpower L D u ∧ ∀ᶠ a in (L : Filter ℕ),
      ∃ (J : CoeffField) (_ : NumberField J), Gaussian.field ≤ J ∧ Module.finrank ℚ J ≤ D a ∧
      (D a:ℝ) ≤ fineScale u δ a ∧
      ∀ (F : N.FineSheet a j (fineRadius u κ a)) (p : DiskObstruction.ZPoly (dimension N.s)), p ≠ 0 →
        let U := ball (x a ∘ j) (fineRadius u κ a) ∩ principal p
        ∀ (q : ℕ) (E : CoeffField) [NumberField E], J ≤ E → (Module.finrank ℚ E:ℝ) ≤ fineScale u δ a →
          ∀ (ι : Type) [Finite ι] (T W : ι → Set (Vec q)) (π : Fin n → Fin q) (P : PrimeChart.Spec q) (b : ℕ),
            F.Cover E P π U T W b → Affine.HeightSampling E P (π ∘ j) →
            ∀ i₀, F.DiskSaving E T π U b (fineScale u ε a) ((fineScale u κ a)^(1-ε)) i₀ := by
  obtain ⟨ε,δ,he,hd,h⟩ := returns_of_realization hu (fun i => hm (j i)) hj hκ le_rfl
  obtain ⟨D,hD,hdeg⟩ := N.exists_fiberSupport hu hm hj hκ
  obtain ⟨c,hc,hl⟩ := N.exists_relativeLift hu hm hj hκ
  have hδ : 0 < δ/2 := by linarith
  refine ⟨ε,δ/2,he,hδ,D,hD,?_⟩
  filter_upwards [h,hdeg,hl,subpower_fineScale hu.2 hδ hD zero_lt_one,subpower_fineScale hu.2 hd hc zero_lt_one,
    hu.2.eventually (eventually_ge_atTop 1)] with a h hdeg hl hD hc ha
  have h₀ : (1:ℝ) ≤ u a := Nat.one_le_cast.mpr ha
  have h₁ : (D a:ℝ) ≤ fineScale u (δ/2) a := by simpa using hD
  have h₂ : (c a:ℝ) ≤ fineScale u δ a := by simpa using hc
  obtain ⟨J,hJ,hG,hJ',hdeg⟩ := hdeg
  refine ⟨J,hJ,hG,hJ',h₁,?_⟩
  intro F p hp
  dsimp only
  intro q E fE hE hE' ι fι T W π P b hs H i₀
  letI := fE
  letI := fι
  have : Nonempty ι := ⟨i₀⟩
  let U := ball (x a ∘ j) (fineRadius u κ a) ∩ principal p
  have ho : IsOpen U := isOpen_ball.inter (principal_open p)
  have hn : U.Nonempty := by
    have hi : Function.Injective (DiskObstruction.cast (dimension N.s)) :=
      MvPolynomial.map_injective (Int.castRingHom ℂ) Int.cast_injective
    have he : DiskObstruction.cast _ p ≠ 0 := fun hh => hp (hi (hh.trans (map_zero _).symm))
    obtain ⟨v,hv,hw⟩ := ((PrimeChart.frequently_eval_ne he _).and_eventually (ball_mem_nhds (x a ∘ j) F.pos)).exists
    exact ⟨v,hw,hv⟩
  obtain ⟨e,he,he',hm⟩ := hs.realizes ho hn Set.inter_subset_left (hdeg E hE) (hG.trans hE) H
  have hr : (e:ℝ) ≤ b * (u a:ℝ)^δ := by
    calc
      _ ≤ b * (D a:ℝ) * (Module.finrank ℚ E:ℝ) := by exact_mod_cast he'
      _ ≤ b * fineScale u (δ/2) a * fineScale u (δ/2) a := by
        have : 0 ≤ fineScale u (δ/2) a := (Nat.cast_nonneg _).trans h₁
        gcongr
      _ = _ := by unfold fineScale; rw [mul_assoc,← Real.rpow_add (by linarith),add_halves]
  exact F.diskSaving_of_saving (hG.trans hE) Set.inter_subset_left hl h₂
    (h (fineScale u κ a) le_rfl le_rfl p hp q E ι (F.liftedHits π T) (π ∘ j) b e ((u a:ℝ)^δ)
      he hr (Real.one_le_rpow h₀ hd.le) le_rfl hm i₀)

end
end ZilberPink.Precision.Locus.MaximalSystem
