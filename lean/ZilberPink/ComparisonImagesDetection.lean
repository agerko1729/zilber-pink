import ZilberPink.ComparisonImagesMarking
import ZilberPink.ComparisonMovingBases
import ZilberPink.DyadicIndexHeight

/-!
# Invariant detection in one reference lattice

Changing the reference polarization once costs at most a
polynomial in the original marked bound. The subpower test
can use the full integral local group in every fixed degree.
-/

namespace ZilberPink.Coordinates.Variation

open Tensor Set IntegralImages
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r) (z : X) {Q : Matrix (Fin r) (Fin r) ℚ} (N : ℕ → ℕ → ℕ)

theorem genericMark_of_basis (e : RationalChange r) (he : e.integral)
    (hp : ∀ v u, pairing Q (e.l.mulVec v) (e.l.mulVec u) = pairing (V.Q z) v u) :
    ∃ d : ℕ, ∀ (Z : Subvariety X) (x : X), x ∈ (Z : Set X) → V.dimPointLie x = V.data.g Z →
      ∀ {b : ℕ}, 2 ≤ b → V.MarkedBasisBound Q x (fun m k => b^N m k) →
        ∃ s : V.GenericMark z Z, s.x = x ∧ s.height ≤ b^d := by
  let p := V.testFormat
  obtain ⟨d,hd⟩ := (e⁻¹).basisHeight_map V.weight V.label p.1 p.2
  refine ⟨(3+N p.1 p.2)*d,?_⟩
  rintro Z x hx hm b hb ⟨f,hf,hg,hB,h⟩
  have hv (u v) : pairing (V.Q z) ((e⁻¹*f).l.mulVec u) ((e⁻¹*f).l.mulVec v) = pairing (V.Q x) u v := by
    rw [← hp,Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,← RationalChange.mul_l,← mul_assoc,mul_inv_cancel,one_mul,hg]
  let s : V.GenericMark z Z := ⟨x,hx,hm,e⁻¹*f,RationalChange.integral_comp ⟨he.2,he.1⟩ hf,hv⟩
  have ha : s.frame = (e⁻¹).l * (f.l * V.H x x) := by
    change (e⁻¹*f).l * _ = _
    rw [RationalChange.mul_l,mul_assoc]
  have hn : pointBasisHeight V.weight V.label (f.l * V.H x x) ≤ b^N p.1 p.2 := basisHeight_le _ _ _ _ _ (h p.1 p.2)
  refine ⟨s,rfl,?_⟩
  change basisHeight V.weight V.label s.frame p.1 p.2 ≤ _
  rw [ha,pow_mul]
  apply (hd hB (ha ▸ s.polarized)).trans
  apply Nat.pow_le_pow_left
  have hl : 1 ≤ b^N p.1 p.2 := one_le_pow₀ (by omega)
  exact (show 2+pointBasisHeight V.weight V.label (f.l * V.H x x) ≤ 3*b^N p.1 p.2 by omega).trans (mul_pow_le hb 3 _)

end
end ZilberPink.Coordinates.Variation

namespace ZilberPink.Legendre.IsogenyHeight

open Coordinates Filter Set DyadicOrbit.MatrixRows DyadicOrbit.ShortRows
noncomputable section

variable {X J : Type} [TopologicalSpace X] [IrreducibleSpace X] [Finite J]
    {n r : ℕ} {M : ProjectiveModel X n} {V : Variation M r} {Q : Matrix (Fin r) (Fin r) ℚ}
    (hs : M.Smooth) (hM : M.StableOverAlgebraics) (hw : V.weight = 1)
    (U : J → UpperCharts M) (hU : ∀ x, MarkedBlocks V Q x (fun i => (U i).value x x))

include hs hM hw hU

theorem marked_height_of_frozen (z : X) :
    ∃ d : ℕ, ∀ Z : Subvariety X, Chow.DefinedOverAlgebraics M.chow (Z : Set X) →
      ∀ b : ℕ, FrozenMatches U Z b → ∃ s : V.GenericMark z Z, s.height ≤ (max (2+M.chartCost Z) b)^d := by
  obtain ⟨N,_,hN⟩ := cost_of_frozen_matches hs hM hw U hU
  obtain ⟨e,he,hp,_⟩ := hU z
  obtain ⟨d,hd⟩ := V.genericMark_of_basis z N e he hp
  refine ⟨d,fun Z hZ b hb => ?_⟩
  obtain ⟨x,hx,hm⟩ := (V.group_isGreatest Z).1
  obtain ⟨s,_,h⟩ := hd Z x hx hm ((Nat.le_add_right ..).trans (le_max_left ..)) ((hN Z hZ b hb).2 x hx hm)
  exact ⟨s,h⟩

theorem detection_of_frozen {I : Ultrafilter ℕ} {u b : ℕ → ℕ} {Z : ℕ → Subvariety X} (z : X)
    (hu : Tendsto u (I : Filter ℕ) atTop) (hc : Subpower I (M.chartCost ∘ Z) u) (hb : Subpower I b u)
    (hz : ∀ i, Chow.DefinedOverAlgebraics M.chow (Z i : Set X)) (hf : ∀ i, FrozenMatches U (Z i) (b i)) :
    ∃ s : ∀ i, V.GenericMark z (Z i), ∀ d (m : ℕ → ℕ),
      InvariantDetection I u m (fun i => coefficientAction (PadicLie.representation (s i).dyadic) d) := by
  obtain ⟨k,hk⟩ := marked_height_of_frozen hs hM hw U hU z
  choose s h using fun i => hk (Z i) (hz i) (b i) (hf i)
  have ht := (((subpower_const hu 2).add hu hc).max hb).pow k
  exact ⟨s,Variation.detection_of_marked_height s hu (subpower_of_le ht (.of_forall h))⟩

theorem detection_of_full {I : Ultrafilter ℕ} {u : ℕ → ℕ} {Z : ℕ → Subvariety X} (z : X)
    (hu : Tendsto u (I : Filter ℕ) atTop) (hc : Subpower I (M.chartCost ∘ Z) u)
    (hz : ∀ i, Chow.DefinedOverAlgebraics M.chow (Z i : Set X)) (hf : ∀ i, V.data.p (Z i) = V.data.a (Z i)) :
    ∃ s : ∀ i, V.GenericMark z (Z i), ∀ d (m : ℕ → ℕ),
      InvariantDetection I u m (fun i => coefficientAction (PadicLie.representation (s i).dyadic) d) :=
  detection_of_frozen hs hM hw U hU z hu hc (subpower_const hu 0) hz fun i => frozen_of_full hs hw hU (hf i)

theorem polynomialMarkedHeight_of_frozen {k : ℕ}
    (hf : ∀ Z : Subvariety X, Chow.DefinedOverAlgebraics M.chow (Z : Set X) → FrozenMatches U Z ((2+M.chartCost Z)^k)) :
    V.PolynomialMarkedHeight := by
  obtain ⟨z⟩ := (inferInstance : Nonempty X)
  obtain ⟨d,hd⟩ := marked_height_of_frozen hs hM hw U hU z
  refine ⟨z,(k+1)*d,fun Z hZ => ?_⟩
  obtain ⟨s,h⟩ := hd Z hZ _ (hf Z hZ)
  rw [pow_mul]
  exact ⟨s,h.trans (Nat.pow_le_pow_left
    (max_le (Nat.le_self_pow (Nat.succ_ne_zero k) _) (Nat.pow_le_pow_right (by omega) (Nat.le_succ k))) _)⟩

theorem polynomialMarkedHeight_of_determinants (h : DeterminantBound) : V.PolynomialMarkedHeight := by
  obtain ⟨_,hf⟩ := h.frozen U hs hM
  exact polynomialMarkedHeight_of_frozen hs hM hw U hU hf

end
end ZilberPink.Legendre.IsogenyHeight
