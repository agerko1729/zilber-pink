import ZilberPink.HiggsScalarVector
import ZilberPink.PhysicalIndexGeometry

/-!
# Arithmetic descent of the filtration on an arithmetic connection

The condition on endomorphisms holds for full monodromy Lie
algebra and for irreducible complex monodromy. The hypotheses
on the connection place no arithmetic condition on the filtration.
-/

namespace ZilberPink.Fuchsian

open Coordinates AffineLine PlaneVariation FilteredLine ArithmeticDerivation
noncomputable section

variable {r : ℕ} {P : Finset ℂ} {V : Variation (model P) r} {x : Space P}

/-- An unfiltered logarithmic realization with arithmetic connection matrix. -/
def ArithmeticConnection (V : Variation (model P) r) : Prop :=
  ∃ B, ArithmeticRegular P B ∧ LogarithmicEnds P B ∧ Nonempty (Realization V B)

private theorem id_filtered (V : Variation (model P) r) :
    V.RationalFiltered V (fun _ => LinearEquiv.refl ℂ (Vec r)) := by
  have h (i j : Fin r) : ∃ q : ℚ, (q:ℂ) = (Pi.single j (1:ℂ) : Vec r) i := by
    exact ⟨if i = j then 1 else 0,by rw [Pi.single_apply]; split_ifs <;> simp⟩
  exact ⟨fun _ => h,fun _ => h,fun x => (V.openPatch _ _ (V.covers x)).mono fun _ ht => ⟨ht,ht,fun _ => rfl⟩,
    fun _ _ => Set.image_id _,fun _ _ => Set.image_id _⟩

theorem ArithmeticConnection.comparison (h : ArithmeticConnection V) (hp : ∀ t ∈ P, IsAlgebraic ℚ t)
    (F : Global V (line_curve P)) : ∃ B G, ArithmeticComparison F B G := by
  obtain ⟨B,hB,hl,⟨C⟩⟩ := h
  let J := fun _ : Space P => LinearEquiv.refl ℂ (Vec r)
  have hJ : V.RationalFiltered V J := id_filtered V
  have he := C.gauge_horizontal F.realization J hJ
  exact ⟨B,_,hB.equivariant hp,C.regular_of_logarithmicEnds hl,
    he.regular_of_logarithmicEnds hl F.logarithmicEnds,he,fun z hz =>
      Matrix.det_ne_zero_of_left_inverse (C.gauge_inverse F.realization J (of z hz))⟩

theorem ArithmeticConnection.filtered (h : ArithmeticConnection V) (hp : ∀ t ∈ P, IsAlgebraic ℚ t)
    (hv : HiggsGerm.EndVanishing V) :
    ∃ (B : ℂ → Mat r) (E : Realization V B), ArithmeticRegular P B ∧ LogarithmicEnds P B ∧
      (∀ z p, E.filtration z p = step V.label 1 p) := by
  obtain ⟨F,ha⟩ := V.exists_adapted_global (line_curve P)
  obtain ⟨B,G,hg⟩ := h.comparison hp F
  let U : FilteredLine.Data r := fun _ => F.connection
  have hU : RationalInParameter P U := fun _ => F.regular
  have he : ArithmeticModel P V.label (vectorData U) := by
    apply (arithmeticModel_iff_invariant hp hU.vectorData).mpr
    intro σ
    rw [← vectorData_act]
    exact (hg.vector hp ha hv σ).vectorData (A := U) (B := act U σ)
      F.logarithmicEnds (F.realization.conjugate_logarithmicEnds F.logarithmicEnds hp σ)
  obtain ⟨T,ht,hT⟩ := he
  have hh := hT.logarithmic F.logarithmicEnds
  obtain ⟨L,K,hf,hk,hi⟩ := hT
  have hL (t) (hz : t ∉ P) : (L t).det ≠ 0 := Matrix.det_ne_zero_of_right_inverse (hi t hz).2
  refine ⟨T none,reframe (A := vectorData U) F.realization hf hL,ht none,hh,fun z p => ?_⟩
  have hn := reframe_filtration (A := vectorData U) F.realization hf hL z p
  exact hn.trans ((congrArg (Set.image (L (coord z)).mulVec) (F.adapted_filtration ha z p)).trans
    (hf.steps hk (coord_notMem z) (hi _ (coord_notMem z)).2 p))

theorem Physical.filtered_of_index (hp : ∀ t ∈ P, IsAlgebraic ℚ t)
    (hi : Scott.Irreducible (V.piMatrices ((model P).point x))) (hr : 0 < rigidityIndex V x) :
    ∃ (B : ℂ → Mat r) (E : Realization V B), ArithmeticRegular P B ∧ LogarithmicEnds P B ∧
      (∀ z p, E.filtration z p = step V.label 1 p) := by
  have h : ArithmeticConnection V := Physical.arithmetic_of_index hp hi hr
  exact h.filtered hp (HiggsGerm.endVanishing_of_irreducible hi)

variable (D : V.MonodromySplit (smooth P) x)

theorem FilteredLine.arithmetic_iff_connection (hp : ∀ t ∈ P, IsAlgebraic ℚ t) :
    (∃ T, Presents D D.moving.variation.label T ∧ Defined P T) ↔ ArithmeticConnection D.moving.variation := by
  constructor
  · rintro ⟨T,ht,hT⟩
    exact ⟨T none,hT none,ht.2.1,⟨ht.2.2.choose⟩⟩
  intro h
  obtain ⟨F,ha⟩ := D.moving.variation.exists_adapted_global (line_curve P)
  obtain ⟨B,G,hg⟩ := h.comparison hp F
  have hu := presents_operationData D F ha
  rw [hu.exists_iff_model,arithmeticModel_iff_invariant hp hu.1]
  exact fun σ => (hu.iso_iff_vector hp σ).mpr (hg.vector hp ha (HiggsGerm.endVanishing_of_full D.fullLie) σ)

theorem Physical.moving_of_index (hp : ∀ t ∈ P, IsAlgebraic ℚ t)
    (hi : Scott.Irreducible (D.moving.variation.piMatrices ((model P).point x)))
    (hr : 0 < rigidityIndex D.moving.variation x) :
    ∃ T, Presents D D.moving.variation.label T ∧ Defined P T :=
  (FilteredLine.arithmetic_iff_connection D hp).mpr (Physical.arithmetic_of_index hp hi hr)

end
end ZilberPink.Fuchsian
