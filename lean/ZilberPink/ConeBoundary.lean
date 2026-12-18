import ZilberPink.ProjectiveAnalyticCone

/-!
# Equations on a quasi-projective base and its boundary

Fix any presentation by a difference of algebraic cones.
Adjoin the missing cone to the cone over a given locus. Along
the model, ambient equations in chart coordinates give equations
for this union. Away from the classical closure of the locus,
only the missing cone contributes.
-/

namespace ZilberPink.Coordinates.ProjectiveModel

open ComplexGerms Set Filter
open scoped Topology

variable {X : Type*} [TopologicalSpace X] {n : ℕ} (M : ProjectiveModel X n)

/-- Two cones presenting the locally closed embedding. -/
structure ConePresentation where
  C : Set (Vec n)
  D : Set (Vec n)
  algebraicC : AlgebraicCone C
  algebraicD : AlgebraicCone D
  model : ∀ v ≠ 0, v ∈ C \ D ↔ ∃ x, ∃ a : ℂ, a ≠ 0 ∧ v = a • M.rep x

instance : Nonempty M.ConePresentation := by
  obtain ⟨C, D, hC, hD, h⟩ := M.locallyClosed
  exact ⟨⟨C, D, hC, hD, h⟩⟩

namespace ConePresentation

variable {M} (P : M.ConePresentation) {A : Set X} {v : Vec n}

/-- Nonzero representatives of the omitted part of the presentation. -/
def boundary : Set (Vec n) := (P.C ∩ P.D) \ {0}

/-- Add the excluded algebraic cone to the cone over a locus. -/
def filled (A : Set X) : Set (Vec n) := M.coneOf A ∪ P.D

theorem cone_subset (hv : v ∈ M.coneOf A) (hn : v ≠ 0) : v ∈ P.C \ P.D :=
  (P.model v hn).mpr ((M.coneOf_subset_repCone A hv).resolve_left hn)

@[simp] theorem rep_mem_filled (A : Set X) (x : X) : M.rep x ∈ P.filled A ↔ x ∈ A := by
  have hn := ((P.model _ (M.nonzero x)).mpr ⟨x, 1, one_ne_zero, (one_smul ℂ _).symm⟩).2
  simp only [filled, mem_union, rep_mem_coneOf, hn, or_false]

theorem zerosAt_of_isClosed (hA : IsClosed A) (hn : v ≠ 0) : ZerosAt (P.filled A) v := by
  obtain ⟨E, hE, he⟩ := (M.closed_iff _).mp hA
  apply (((P.algebraicC.zerosAt v).inter (hE.zerosAt v)).union (P.algebraicD.zerosAt v)).congr
  filter_upwards [eventually_ne_nhds hn] with w hw
  constructor
  · rintro (⟨hc, hew⟩ | hd)
    · by_cases hd : w ∈ P.D
      · exact Or.inr hd
      obtain ⟨x, a, ha, rfl⟩ := (P.model w hw).mp ⟨hc, hd⟩
      have hx : x ∈ A := by
        rw [he, mem_preimage, ← inv_smul_smul₀ ha (M.rep x)]
        exact hE.2 _ hew _ (inv_ne_zero ha)
      exact Or.inl (Or.inr ⟨x, hx, a, ha, rfl⟩)
    · exact Or.inr hd
  · rintro (h | hd)
    · refine Or.inl ⟨(P.cone_subset h hw).1, ?_⟩
      obtain ⟨x, hx, a, ha, rfl⟩ := h.resolve_left hw
      rw [he] at hx
      exact hE.2 _ hx _ ha
    · exact Or.inr hd

theorem zerosAt_outside_closure (hv : v ∉ closure (M.coneOf A)) : ZerosAt (P.filled A) v := by
  apply (P.algebraicD.zerosAt v).congr
  filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hv] with w hw
  exact ⟨Or.inr, fun h => h.resolve_left (fun h' => hw (subset_closure h'))⟩

private theorem zerosAt_model (hA : M.ChartAnalyticSet A) (hv : v ∈ P.C \ P.D) (hn : v ≠ 0) :
    ZerosAt (P.filled A) v := by
  obtain ⟨x, c, hc, rfl⟩ := (P.model v hn).mp hv
  obtain ⟨j, hj, F, ha, he⟩ := hA x
  let q := fun w : Vec n => fun i => w i / w j
  have hq (y : X) (a : ℂ) (ha : a ≠ 0) : q (a • M.rep y) = M.chart j y :=
    funext fun _ => mul_div_mul_left _ _ ha
  have hq' : AnalyticAt ℂ q (c • M.rep x) :=
    analyticAt_pi_iff.mpr fun i => (analyticAt_pi_iff.mp analyticAt_id i).div
      (analyticAt_pi_iff.mp analyticAt_id j) (mul_ne_zero hc hj)
  have hF : ZerosAt {u | ∀ f ∈ F, f u = 0} (M.chart j x) :=
    ⟨F, ha, Eventually.of_forall fun _ => Iff.rfl⟩
  apply ((P.algebraicC.zerosAt _).inter (hF.preimage hq' (hq x c hc))).congr
  filter_upwards [he.lift_rep hc, eventually_ne_nhds hn, P.algebraicD.isClosed.isOpen_compl.mem_nhds hv.2]
    with w hw hnw hd
  constructor
  · rintro ⟨hwc, hz⟩
    obtain ⟨y, a, ha, rfl⟩ := (P.model w hnw).mp ⟨hwc, hd⟩
    have h := (hw y a ha rfl).2
    rw [← hq y a ha] at h
    exact Or.inl (Or.inr ⟨y, h.mpr hz, a, ha, rfl⟩)
  · intro h
    have ht := h.resolve_right hd
    refine ⟨(P.cone_subset ht hnw).1, ?_⟩
    obtain ⟨y, hy, a, ha, rfl⟩ := ht.resolve_left hnw
    change ∀ f ∈ F, f (q (a • M.rep y)) = 0
    rw [hq y a ha]
    exact (hw y a ha rfl).2.mp hy

/-- Only boundary points approached by the locus need extra equations. -/
def BoundaryEquations (A : Set X) : Prop :=
  ∀ v ∈ P.boundary ∩ closure (M.coneOf A), ZerosAt (P.filled A) v

theorem analyticCone_filled (hA : M.ChartAnalyticSet A) (hb : P.BoundaryEquations A) :
    AnalyticCone (P.filled A) := by
  refine ⟨Or.inl (Or.inl rfl), ?_, ?_⟩
  · intro v hv a
    by_cases ha : a = 0
    · exact Or.inl (Or.inl (by rw [ha, zero_smul]))
    rcases hv with (rfl | ⟨x, hx, c, hc, rfl⟩) | h
    · exact Or.inl (Or.inl (smul_zero a))
    · exact Or.inl (Or.inr ⟨x, hx, a * c, mul_ne_zero ha hc, smul_smul _ _ _⟩)
    · exact Or.inr (P.algebraicD.2 _ h a ha)
  intro v hn
  by_cases h : v ∈ closure (M.coneOf A)
  swap
  · exact P.zerosAt_outside_closure h
  have hc : v ∈ P.C := by
    apply P.algebraicC.isClosed.mem_of_frequently_of_tendsto _ tendsto_id
    exact ((mem_closure_iff_frequently.mp h).and_eventually (eventually_ne_nhds hn)).mono
      (fun w hw => (P.cone_subset hw.1 hw.2).1)
  by_cases hd : v ∈ P.D
  · exact hb v ⟨⟨⟨hc, hd⟩, hn⟩, h⟩
  · exact P.zerosAt_model hA ⟨hc, hd⟩ hn

end ConePresentation
end ZilberPink.Coordinates.ProjectiveModel
