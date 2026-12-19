import ZilberPink.OrbitLineZero

/-!
# Uniform strict saving when there are no independent coordinates
-/

namespace ZilberPink.Precision.Locus.MaximalSystem

open Coordinates Filter Metric Separation DiskMoments DiskMoments.FieldCover
open scoped Topology
noncomputable section

variable {n q a : ℕ} {L : Ultrafilter ℕ} {u : ℕ → ℕ} {g κ : ℝ} {x : ℕ → Vec n}
open SheetReturns LineApprox.LocalPacket.Cluster
variable {N : MaximalSystem L u x} {j : Fin (dimension N.s) ↪ Fin n} {R : ℝ}
    {π : Fin n → Fin q} {b c : ℕ} {E : CoeffField} {P : PrimeChart.Spec q} {C : CoordinateCover π b}

theorem disk_returns_zero (N : MaximalSystem L u x) {j : Fin (dimension N.s) ↪ Fin n}
    (hu : 0 ≤ g ∧ Tendsto u (L : Filter ℕ) atTop) (hm : ∀ i, Moderate L u g (fun a => x a i))
    (hj : IndependentResidue L u g (fun a => x a ∘ j)) (hk : g < κ) (hd : dimension N.s = 0) :
    ∃ ε δ : ℝ, 0 < ε ∧ 0 < δ ∧ ∀ᶠ a in (L : Filter ℕ),
      ∀ (F : N.FineSheet a j (fineRadius u κ a)) (q : ℕ) (E : CoeffField) [NumberField E], Gaussian.field ≤ E →
        (Module.finrank ℚ E:ℝ) ≤ fineScale u δ a →
        ∀ (π : Fin n → Fin q) (P : PrimeChart.Spec q) (b : ℕ) (C : CoordinateCover π b)
          (hb : Set.MapsTo F.lift (ball (x a ∘ j) (fineRadius u κ a)) C.base),
            C.OverField E P → C.base ⊆ PrimeChart.locus (N.prime a) →
            ∀ U : Set (Vec (dimension N.s)), U.Nonempty →
              ∀ i₀ : F.labels C hb, F.DiskSaving E (F.sheets C hb) π U
                b (fineScale u ε a) ((fineScale u κ a)^(1-ε)) i₀ := by
  have hκ := hu.1.trans_lt hk
  let ε := κ / (4+κ)
  have hε : 0 < ε := by unfold ε; positivity
  have he : κ*(1-ε) = ε*4 := by unfold ε; field_simp; ring
  obtain ⟨D,hD,hdeg⟩ := N.exists_fineDegree hu hm hj hk
  obtain ⟨t,ht,hl⟩ := N.exists_relativeLift hu hm hj hk
  refine ⟨ε,ε,hε,hε,?_⟩
  filter_upwards [hdeg,hl,(subpower_iff_rpow hu.2).mp hD ε hε,(subpower_iff_rpow hu.2).mp ht ε hε,
    (tendsto_fineScale hu.2 hε).eventually (eventually_ge_atTop 2)] with a hdeg hl hD ht ha F q E fE hE hE' π P b C hb hs hbase U hU i₀
  letI := fE
  let A := fineScale u ε a
  have hpos : 0 ≤ A := (by norm_num : (0:ℝ) ≤ 2).trans ha
  have hp : (fineScale u κ a)^(1-ε) = A^4 := by
    unfold A fineScale
    rw [← Real.rpow_mul (Nat.cast_nonneg _),he,← Real.rpow_mul_natCast (Nat.cast_nonneg _) ε 4]
    norm_num
  refine F.saving_of_zero hd hb hs hE (hdeg.2.coverControl F le_rfl hbase) hl hU hpos ?_ i₀
  change (Module.finrank ℚ E:ℝ) * (D a:ℝ) * ((t a:ℝ)+A) ≤ _
  rw [hp]
  have hD' : (D a:ℝ) ≤ A := hD
  have ht' : (t a:ℝ) ≤ A := ht
  change (Module.finrank ℚ E:ℝ) ≤ A at hE'
  calc
    _ ≤ A*A*(A+A) := by gcongr
    _ = 2*A^3 := by ring
    _ ≤ A*A^3 := mul_le_mul_of_nonneg_right ha (by positivity)
    _ = _ := by ring

end
end ZilberPink.Precision.Locus.MaximalSystem
