import ZilberPink.OrbitComponentFine

/-!
# Absorbing the covering degree into a strict packet saving
-/

namespace ZilberPink.Precision.Locus.MaximalSystem

open Coordinates Filter Metric Separation DiskMoments DiskMoments.FieldCover
open scoped Topology
noncomputable section

variable {n q a : ℕ} {L : Ultrafilter ℕ} {u : ℕ → ℕ} {g κ : ℝ} {x : ℕ → Vec n}
open SheetReturns Set

variable {N : MaximalSystem L u x} {j : Fin (dimension N.s) ↪ Fin n} {R : ℝ}
    {π : Fin n → Fin q} {b : ℕ} {C : CoordinateCover π b} {E : CoeffField}

namespace FineSheet
variable (F : N.FineSheet a j R) (hb : MapsTo F.lift (ball (x a ∘ j) R) C.base)

/-- The fine inequality after the entire covering degree has been absorbed. -/
def LevelSaving (E : CoeffField) (U : Set (Vec (dimension N.s))) (A B : ℝ) (i : F.labels C hb) : Prop :=
  F.DiskSaving E (fun t : F.arithmeticLabels hb E i => F.sheets C hb t.val) π U 1 A B ⟨i,rfl⟩

theorem absorb_level [NumberField E] {U : Set (Vec (dimension N.s))} {i : F.labels C hb} {ε γ : ℝ}
    (hu : 1 ≤ u a) (he : 0 < ε) (hg : γ ≤ κ*(ε/2)) (hd : (b:ℝ) ≤ fineScale u γ a)
    (hs : F.ComponentSaving hb E U (fineScale u ε a) ((fineScale u κ a)^(1-ε)) i) :
    F.LevelSaving hb E U (fineScale u (ε/2) a) ((fineScale u κ a)^(1-ε/2)) i := by
  obtain ⟨P,d,h,hp,hv,hcost,hm⟩ := hs
  have hu' : (1:ℝ) ≤ u a := Nat.one_le_cast.mpr hu
  have hκ : 0 < fineScale u κ a := Real.rpow_pos_of_pos (zero_lt_one.trans_le hu') _
  have hscale : fineScale u (ε/2) a ≤ fineScale u ε a := Real.rpow_le_rpow_of_exponent_le hu' (by linarith)
  have hdegree : (b:ℝ) ≤ (fineScale u κ a)^(ε/2) := by
    rw [fineScale,← Real.rpow_mul (Nat.cast_nonneg _)]
    exact hd.trans (Real.rpow_le_rpow_of_exponent_le hu' hg)
  have hsave : (b:ℝ) * (fineScale u κ a)^(1-ε) ≤ (fineScale u κ a)^(1-ε/2) := by
    rw [show 1-ε/2 = ε/2+(1-ε) by ring,Real.rpow_add hκ]
    exact mul_le_mul_of_nonneg_right hdegree (Real.rpow_nonneg hκ.le _)
  refine ⟨P,d,h,hp,hv,hcost,fun J _ hJ t => ?_⟩
  obtain ⟨hp,hv⟩ := hm J hJ t
  refine ⟨hp,?_⟩
  simp only [Nat.cast_one,one_mul]
  exact ((add_le_add_right hscale _).trans hv).trans (mul_le_mul_of_nonneg_right hsave hp.le)

end FineSheet

def ComponentBudget (N : MaximalSystem L u x) (a : ℕ) (j : Fin (dimension N.s) ↪ Fin n) (κ ε δ : ℝ) : Prop :=
  Nonempty (N.FineSheet a j (fineRadius u κ a)) ∧
  ∀ (F : N.FineSheet a j (fineRadius u κ a)) (q : ℕ) (E : CoeffField) [NumberField E], Gaussian.field ≤ E →
    (Module.finrank ℚ E:ℝ) ≤ fineScale u δ a →
    ∀ (π : Fin n → Fin q) (b : ℕ) (C : CoordinateCover π b) [PreconnectedSpace C.base]
      (hb : MapsTo F.lift (ball (x a ∘ j) (fineRadius u κ a)) C.base),
        ArithmeticPiece E C.total → (∀ y ∈ C.base, ∃ d, ComplexGerms.RegularAt C.base y d) →
        C.base ⊆ PrimeChart.locus (N.prime a) →
        ∀ (p : DiskObstruction.ZPoly (dimension N.s)), p ≠ 0 → ∀ i₀ : F.labels C hb,
          (dimension N.s ≤ 1 ∨ ∀ P, Affine.ideal E P = ArithmeticPiece.localIdeal E C.total (F.atCenter hb i₀).val →
            Affine.HeightSampling E P (π ∘ j)) →
          F.ComponentSaving hb E (ball (x a ∘ j) (fineRadius u κ a) ∩ principal p)
            (fineScale u ε a) ((fineScale u κ a)^(1-ε)) i₀

theorem exists_componentBudget (N : MaximalSystem L u x)
    (hu : 0 ≤ g ∧ Tendsto u (L : Filter ℕ) atTop) (hm : ∀ i, Moderate L u g (fun a => x a i))
    (hg : Gap L u g x) :
    ∃ j : Fin (dimension N.s) ↪ Fin n, IndependentResidue L u g (fun a => x a ∘ j) ∧
      ∀ κ > g, ∃ ε δ : ℝ, 0 < ε ∧ 0 < δ ∧ ∀ᶠ a in (L : Filter ℕ), N.ComponentBudget a j κ ε δ := by
  by_cases hd : dimension N.s ≤ 1
  · obtain ⟨j,hj,h⟩ := N.disk_returns_component_small hu hm hg hd
    refine ⟨j,hj,fun κ hk => ?_⟩
    obtain ⟨ε,δ,he,hd,h⟩ := h κ hk
    refine ⟨ε,δ,he,hd,?_⟩
    filter_upwards [h] with a h
    exact ⟨h.1,fun F q E _ hE hdeg π b C _ hb hc hr hbase p hp i₀ _ =>
      h.2 F q E hE hdeg π b C hb hc hr hbase p hp i₀⟩
  obtain ⟨j,hj,h⟩ := N.disk_returns_component hu hm hg
  refine ⟨j,hj,fun κ hk => ?_⟩
  obtain ⟨ε,δ,he,hh,h⟩ := h κ κ hk le_rfl
  refine ⟨ε,δ,he,hh,?_⟩
  filter_upwards [h] with a h
  obtain ⟨hF,h⟩ := (h (fineScale u κ a) le_rfl le_rfl).2 _ le_rfl le_rfl
  exact ⟨hF,fun F q E _ hE hdeg π b C _ hb hc hr hbase p hp i₀ hs =>
    h F q E hE hdeg π b C hb hc hr hbase p hp i₀ (hs.resolve_left hd)⟩

end
end ZilberPink.Precision.Locus.MaximalSystem
