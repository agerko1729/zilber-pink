import ZilberPink.OrbitComponentLabels
import ZilberPink.OrbitPacketsFine
import ZilberPink.OrbitLineSmall

/-!
# Fine returns on arithmetic components of finite covers

The hypothesis on height sampling is only needed on the component
through the designated lift. At fixed depth with at most one
independent coordinate that hypothesis can be dropped.
-/

namespace ZilberPink.Precision.Locus.MaximalSystem

open Coordinates Filter Metric Separation DiskMoments DiskMoments.FieldCover
open scoped Topology
noncomputable section

variable {n q a : ℕ} {L : Ultrafilter ℕ} {u : ℕ → ℕ} {g κ : ℝ} {x : ℕ → Vec n}
open SheetReturns

theorem disk_returns_component (N : MaximalSystem L u x)
    (hu : 0 ≤ g ∧ Tendsto u (L : Filter ℕ) atTop) (hm : ∀ i, Moderate L u g (fun a => x a i))
    (hg : Gap L u g x) :
    ∃ j : Fin (dimension N.s) ↪ Fin n, IndependentResidue L u g (fun a => x a ∘ j) ∧
      ∀ κ K : ℝ, g < κ → κ ≤ K → ∃ ε δ : ℝ, 0 < ε ∧ 0 < δ ∧ ∀ᶠ a in (L : Filter ℕ),
        ∀ k : ℝ, fineScale u κ a ≤ k → k ≤ fineScale u K a → depthRadius k ≤ fineRadius u κ a ∧
        ∀ R : ℝ, depthRadius k ≤ R → R ≤ fineRadius u κ a → Nonempty (N.FineSheet a j R) ∧
          ∀ (F : N.FineSheet a j R) (q : ℕ) (E : CoeffField) [NumberField E], Gaussian.field ≤ E →
            (Module.finrank ℚ E:ℝ) ≤ fineScale u δ a →
            ∀ (π : Fin n → Fin q) (b : ℕ) (C : CoordinateCover π b) [PreconnectedSpace C.base]
              (hb : Set.MapsTo F.lift (ball (x a ∘ j) R) C.base),
                ArithmeticPiece E C.total → (∀ y ∈ C.base, ∃ d, ComplexGerms.RegularAt C.base y d) →
                C.base ⊆ PrimeChart.locus (N.prime a) →
                ∀ (p : DiskObstruction.ZPoly (dimension N.s)), p ≠ 0 → ∀ i₀ : F.labels C hb,
                  (∀ P, Affine.ideal E P = ArithmeticPiece.localIdeal E C.total (F.atCenter hb i₀).val →
                    Affine.HeightSampling E P (π ∘ j)) →
                  F.ComponentSaving hb E (ball (x a ∘ j) (depthRadius k) ∩ principal p)
                    (fineScale u ε a) (k^(1-ε)) i₀ := by
  obtain ⟨j,hj,h⟩ := N.disk_returns_overField hu hm hg
  refine ⟨j,hj,fun κ K hk hK => ?_⟩
  obtain ⟨ε,δ,he,hd,h⟩ := h κ K hk hK
  refine ⟨ε,δ,he,hd,?_⟩
  filter_upwards [h] with a h k hk hk'
  obtain ⟨hk,h⟩ := h k hk hk'
  refine ⟨hk,fun R hr hR => ?_⟩
  obtain ⟨hF,h⟩ := h R hr hR
  refine ⟨hF,?_⟩
  intro F q E fE hE hdeg π b C hC hb hc hr hbase p hp i₀ hs
  letI := fE
  letI := hC
  exact F.componentSaving hb hc hr i₀ fun D P hD hP =>
    h F q E hE hdeg π P b D.cover hb hD hbase (hs _ hP) p hp

theorem disk_returns_component_small (N : MaximalSystem L u x)
    (hu : 0 ≤ g ∧ Tendsto u (L : Filter ℕ) atTop) (hm : ∀ i, Moderate L u g (fun a => x a i))
    (hg : Gap L u g x) (hd : dimension N.s ≤ 1) :
    ∃ j : Fin (dimension N.s) ↪ Fin n, IndependentResidue L u g (fun a => x a ∘ j) ∧
      ∀ κ > g, ∃ ε δ : ℝ, 0 < ε ∧ 0 < δ ∧ ∀ᶠ a in (L : Filter ℕ),
        Nonempty (N.FineSheet a j (fineRadius u κ a)) ∧
        ∀ (F : N.FineSheet a j (fineRadius u κ a)) (q : ℕ) (E : CoeffField) [NumberField E], Gaussian.field ≤ E →
          (Module.finrank ℚ E:ℝ) ≤ fineScale u δ a →
          ∀ (π : Fin n → Fin q) (b : ℕ) (C : CoordinateCover π b) [PreconnectedSpace C.base]
            (hb : Set.MapsTo F.lift (ball (x a ∘ j) (fineRadius u κ a)) C.base),
              ArithmeticPiece E C.total → (∀ y ∈ C.base, ∃ d, ComplexGerms.RegularAt C.base y d) →
              C.base ⊆ PrimeChart.locus (N.prime a) →
              ∀ (p : DiskObstruction.ZPoly (dimension N.s)), p ≠ 0 → ∀ i₀ : F.labels C hb,
                F.ComponentSaving hb E (ball (x a ∘ j) (fineRadius u κ a) ∩ principal p)
                  (fineScale u ε a) ((fineScale u κ a)^(1-ε)) i₀ := by
  obtain ⟨j,hj,h⟩ := N.disk_returns_small hu hm hg hd
  refine ⟨j,hj,fun κ hk => ?_⟩
  obtain ⟨ε,δ,he,hd,h⟩ := h κ hk
  refine ⟨ε,δ,he,hd,?_⟩
  filter_upwards [h] with a h
  refine ⟨h.1,?_⟩
  intro F q E fE hE hdeg π b C hC hb hc hr hbase p hp i₀
  letI := fE
  letI := hC
  exact F.componentSaving hb hc hr i₀ fun D P hD _ =>
    h.2 F q E hE hdeg π P b D.cover hb hD hbase p hp

end
end ZilberPink.Precision.Locus.MaximalSystem
