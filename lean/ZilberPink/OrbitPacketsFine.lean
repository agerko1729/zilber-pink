import ZilberPink.OrbitPacketsScale
import ZilberPink.OrbitPacketsRealizes
import ZilberPink.DiskAdelicSpecialization

/-!
# Fine returns over arithmetic covers at a variable depth

The common coefficient field need not contain a field of definition
of the individual complex components. Height sampling on the
arithmetic coordinate ring is a hypothesis.
-/

namespace ZilberPink.Precision.Locus.MaximalSystem

open Coordinates Filter Metric Separation DiskMoments DiskMoments.FieldCover
open scoped Topology
noncomputable section

variable {n q a : ℕ} {L : Ultrafilter ℕ} {u : ℕ → ℕ} {g κ : ℝ} {x : ℕ → Vec n}
open SheetReturns

theorem disk_returns_overField (N : MaximalSystem L u x)
    (hu : 0 ≤ g ∧ Tendsto u (L : Filter ℕ) atTop) (hm : ∀ i, Moderate L u g (fun a => x a i))
    (hg : Gap L u g x) :
    ∃ j : Fin (dimension N.s) ↪ Fin n, IndependentResidue L u g (fun a => x a ∘ j) ∧
      ∀ κ K : ℝ, g < κ → κ ≤ K → ∃ ε δ : ℝ, 0 < ε ∧ 0 < δ ∧ ∀ᶠ a in (L : Filter ℕ),
        ∀ k : ℝ, fineScale u κ a ≤ k → k ≤ fineScale u K a → depthRadius k ≤ fineRadius u κ a ∧
        ∀ R : ℝ, depthRadius k ≤ R → R ≤ fineRadius u κ a → Nonempty (N.FineSheet a j R) ∧
          ∀ (F : N.FineSheet a j R) (q : ℕ) (E : CoeffField) [NumberField E], Gaussian.field ≤ E →
            (Module.finrank ℚ E:ℝ) ≤ fineScale u δ a →
            ∀ (π : Fin n → Fin q) (P : PrimeChart.Spec q) (b : ℕ) (C : CoordinateCover π b)
              (hb : Set.MapsTo F.lift (ball (x a ∘ j) R) C.base),
                C.OverField E P → C.base ⊆ PrimeChart.locus (N.prime a) → Affine.HeightSampling E P (π ∘ j) →
                ∀ (p : DiskObstruction.ZPoly (dimension N.s)), p ≠ 0 → ∀ i₀ : F.labels C hb,
                  F.DiskSaving E (F.sheets C hb) π (ball (x a ∘ j) (depthRadius k) ∩ principal p)
                    b (fineScale u ε a) (k^(1-ε)) i₀ := by
  obtain ⟨j,hj,hF⟩ := N.independent_fine_sheets hu hm hg
  refine ⟨j,hj,fun κ K hκ hK => ?_⟩
  obtain ⟨ε,δ,he,hd,h⟩ := returns_of_realization hu (fun i => hm (j i)) hj hκ hK
  obtain ⟨D,hD,hdeg⟩ := N.exists_fineDegree hu hm hj hκ
  obtain ⟨c,hc,hl⟩ := N.exists_relativeLift hu hm hj hκ
  have hδ : 0 < δ/2 := half_pos hd
  refine ⟨ε,δ/2,he,hδ,?_⟩
  filter_upwards [h,hdeg,hl,subpower_fineScale hu.2 hδ hD zero_lt_one,subpower_fineScale hu.2 hd hc zero_lt_one,
    hu.2.eventually (eventually_ge_atTop 1),hF κ hκ] with a h hdeg hl hD hc ha hF k hk hk'
  have h₀ : (1:ℝ) ≤ u a := Nat.one_le_cast.mpr ha
  have h₁ : (D a:ℝ) ≤ fineScale u (δ/2) a := by simpa using hD
  have h₂ : (c a:ℝ) ≤ fineScale u δ a := by simpa using hc
  refine ⟨depthRadius_anti (Real.one_le_rpow h₀ (hu.1.trans hκ.le)) hk,fun R hr hR => ?_⟩
  refine ⟨⟨hF.some.restrict ((Real.exp_pos _).trans_le hr) hR⟩,?_⟩
  intro F q E fE hE hE' π P b C hb hs hbase hsample p hp i₀
  letI := fE
  let U := ball (x a ∘ j) (depthRadius k) ∩ principal p
  have ho : IsOpen U := isOpen_ball.inter (principal_open p)
  have hn : U.Nonempty := depth_nonempty _ k hp
  have hR' : U ⊆ ball (x a ∘ j) R := Set.inter_subset_left.trans (ball_subset_ball hr)
  obtain ⟨e,he,he',hm⟩ := F.realizes_overField hb hs (hdeg.2.coverControl F hR hbase) ho hn hR' hE hsample
  have ht : (e:ℝ) ≤ b * (u a:ℝ)^δ := by
    calc
      _ ≤ b * (D a:ℝ) * (Module.finrank ℚ E:ℝ) := by exact_mod_cast he'
      _ ≤ b * fineScale u (δ/2) a * fineScale u (δ/2) a := by
        have : 0 ≤ fineScale u (δ/2) a := (Nat.cast_nonneg _).trans h₁
        gcongr
      _ = _ := by unfold fineScale; rw [mul_assoc,← Real.rpow_add (by linarith),add_halves]
  exact F.diskSaving_of_saving hE hR' (hl.restrict hR) h₂
    (h k hk hk' p hp q E _ (F.liftedHits π (F.sheets C hb)) (π ∘ j) b e ((u a:ℝ)^δ)
      he ht (Real.one_le_rpow h₀ hd.le) le_rfl hm i₀)

end
end ZilberPink.Precision.Locus.MaximalSystem
