import ZilberPink.MeasuredVolumeDetector
import ZilberPink.MeasuredDetectorHeight
import ZilberPink.ABFComponent

/-!
# The cost of the component in one fixed degree

The degree depends only on the rank, weight and labels.
The comparison scale of the volume must be bounded by
a fixed power of the precision scale along the sequence.
-/

namespace ZilberPink.Coordinates.Jets

open Module Tensor DyadicOrbit.MatrixRows
noncomputable section

variable {r : ℕ} (w : ℤ) (a : Fin r → ℤ)

def equationDegree := (pointGroup_boundedEquations r (MatrixWords.characterDegree w a)).choose + 1

theorem equationDegree_pos : 0 < equationDegree w a := Nat.zero_lt_succ _

theorem equations_at_degree (B : Mat r) (hB : B.det ≠ 0) :
    BoundedEquations (pointGroup w a B) (equationDegree w a) := by
  obtain ⟨F,hf,he⟩ := (pointGroup_boundedEquations r (MatrixWords.characterDegree w a)).choose_spec w a le_rfl B hB
  exact ⟨F,fun p hp => (hf p hp).trans (Nat.le_succ _),he⟩

def VolumeTest (G : Set (Mat r)) (l : ℕ) (k C : ℝ) : Prop :=
  ∃ (b : PolynomialBasis G l) (e : PolynomialGauge G l),
    Submodule.span ℤ (Set.range b) = integralPolynomials G l ∧
    (∀ i, ‖e (monomialOn G l i)‖ ≤ k^C) ∧
    -(3*C*finrank ℂ (groupPolynomials G l)) ≤ quotientLogVolume b e k

theorem VolumeTest.detector {G : Set (Mat r)} {l : ℕ} {k C : ℝ} (h : VolumeTest G l k C)
    (hG : RationalGroup G) (hd : BoundedEquations G l) (hk : 1 < k) (hC : 0 ≤ C) :
    ∃ D : LineDetector G, D.m ≤ l ∧ D.k ≤ Fintype.card (Slot r l × Slot r l) ∧
      ∀ s, ‖D.v s‖ ≤ k^(4*C*Fintype.card (Slot r l × Slot r l)) := by
  obtain ⟨b,e,hb,he,hv⟩ := h
  obtain ⟨D,hm,hk',hq,hD⟩ := detector_of_log_volume hG hd hk hb he hv
  refine ⟨D,hm.le,hk'.le.trans hq,fun s => (hD s).trans ?_⟩
  exact Real.rpow_le_rpow_of_exponent_le hk.le (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hq) (by positivity))

end
end ZilberPink.Coordinates.Jets

namespace ZilberPink.Coordinates.Variation.ArithmeticPatch

open Filter Precision Separation Tensor MvPolynomial
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r d : ℕ} {M : ProjectiveModel X n}
    {V : Variation M r} {x : X} {L : M.ImmersedPlot (whole X) x d} (D : V.ArithmeticPatch L)

local notation "ν" => n+r*r

variable {I : Ultrafilter ℕ} {u : ℕ → ℕ} {g : ℝ} {y : ℕ → X} {z : ℕ → Vec (n+r*r)}


namespace Representative

variable {D} (P : D.Representative I u g y z)
    (hM : M.StableOverAlgebraics) (hu : 0 ≤ g ∧ Tendsto u (I : Filter ℕ) atTop)
    (hy : Tendsto (M.point ∘ y) (I : Filter ℕ) (𝓝 (M.point x)))


open Jets

def HasVolumeBound : Prop :=
  ∃ (C : ℝ) (c : ℕ), 0 ≤ C ∧ ∀ᶠ a in (I : Filter ℕ), ∃ k : ℝ, 1 < k ∧ k ≤ (u a : ℝ)^c ∧
    VolumeTest (P.jetGroup a) (equationDegree V.weight V.label) k C

include hM hu hy in
theorem jetGroup_reference (hs : M.Smooth) :
    ∀ᶠ a in (I : Filter ℕ), ∃ v ∈ (P.B.Y a : Set X), v ∈ V.patch D.i ∧ V.dimPointLie v = V.data.g (P.B.Y a) ∧
      P.jetGroup a = V.markedGroup D.i v := by
  have ht := D.parameter_zero ▸ D.parameter_analytic.continuousAt.tendsto.comp (P.limit hu hy)
  have hp := D.residue_baseSamples hM hu hy P.close P.gap P.N
  filter_upwards [P.B.immersedPlot hp hu.2 hM,ht.eventually D.eventually_shift] with a hP hi
  obtain ⟨B⟩ := hP
  obtain ⟨t,ht,hi,hG,_,hd,_⟩ := V.germGroup_maximal hs B.toLocalPlot hi.mem
  exact ⟨t,ht,hi,hd,hG⟩

include hM hu hy in
theorem height_of_volume (hs : M.Smooth) (h : P.HasVolumeBound) :
    ∃ N : ℕ, ∀ᶠ a in (I : Filter ℕ), V.intrinsicHeight (P.B.Y a) ≤ (u a)^N := by
  obtain ⟨C,c,hC,h⟩ := h
  let l := equationDegree V.weight V.label
  let q := Fintype.card (Slot r l × Slot r l)
  obtain ⟨A,N,hA,hD⟩ := V.marked_height_of_detector D.i l q
  obtain ⟨m,hm⟩ := exists_nat_ge (4*C*q)
  refine ⟨(c*m+1)*N+1,?_⟩
  have ht : Tendsto (fun a => (u a : ℝ)) (I : Filter ℕ) atTop := tendsto_natCast_atTop_atTop.comp hu.2
  filter_upwards [h,P.jetGroup_reference hM hu hy hs,ht.eventually (eventually_ge_atTop (max 2 A))] with a h href ht
  obtain ⟨v,hv,hi,hg,he⟩ := href
  obtain ⟨k,hk,hu,h⟩ := h
  rw [he] at h
  have hd := equations_at_degree V.weight V.label _ (V.polarized _ _ hi).basis
  obtain ⟨F,h₁,h₂,hF⟩ := h.detector (V.markedGroup_rational hi) hd hk hC
  have hb : k^(4*C*q) ≤ (u a : ℝ)^(c*m) := by
    refine (Real.rpow_le_rpow_of_exponent_le hk.le hm).trans ?_
    rw [Real.rpow_natCast,pow_mul]
    exact pow_le_pow_left₀ (zero_lt_one.trans hk).le hu m
  have hh := hD _ v hv hi hg F h₁ h₂ _ (by positivity) (fun s => (hF s).trans hb)
  have hu' : 2 ≤ (u a : ℝ) := (le_max_left _ _).trans ht
  have h₃ : 1 + (u a : ℝ)^(c*m) ≤ (u a : ℝ)^(c*m+1) := by
    rw [pow_succ]
    have hh := one_le_pow₀ (one_le_two.trans hu') (n := c*m)
    nlinarith only [hh,hu']
  apply (Nat.cast_le (α := ℝ)).mp
  rw [Nat.cast_pow,pow_succ',pow_mul]
  exact hh.trans (mul_le_mul ((le_max_right _ _).trans ht) (pow_le_pow_left₀ (by positivity) h₃ N)
    (by positivity) (Nat.cast_nonneg _))

end Representative
end
end ZilberPink.Coordinates.Variation.ArithmeticPatch
