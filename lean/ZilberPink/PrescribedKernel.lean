import ZilberPink.PrescribedCurve

/-!
# Uniform arithmetic kernel fields on prescribed curves
-/

namespace ZilberPink.Coordinates

open Set Function Filter Module PathCover ProjectiveModel PrimeChart
open RiemannCover GaloisPacket LevelReturn Precision Locus Separation
open scoped Topology
noncomputable section

namespace PrescribedCurve

open MvPolynomial RealSampling Metric
variable {n : ℕ} (C : PrescribedCurve n)

theorem punctures_fixed (σ : ℂ ≃+* ℂ) (hσ : ∀ v ∈ C.J, σ v = v) {z : ℂ} (hz : z ∈ C.P) : σ z ∈ C.P := by
  by_contra hn
  let t : punctured C.P := ⟨σ z,hn⟩
  obtain ⟨x,hx⟩ := C.G.onto (AffineLine.classicalLine _ t)
  let v := C.G.planeModel.F.pos x
  have h : v 0 = σ z := congrArg Subtype.val ((AffineLine.classicalLine C.P).symm_apply_eq.mpr hx)
  have he (p : Pol (n+1)) (hp : ∀ e, p.coeff e ∈ C.J) : eval (σ.symm ∘ v) p = σ.symm (eval v p) := by
    have hm : p.map σ.symm.toRingHom = p := by
      ext e
      rw [coeff_map]
      exact σ.injective ((σ.apply_symm_apply _).trans (hσ _ (hp e)).symm)
    have hu := MvPolynomial.map_eval σ.symm.toRingHom v p
    rw [hm] at hu
    exact hu.symm
  obtain ⟨ha,hb⟩ := (C.equations v).mp (C.G.planeModel.F.pos_mem x)
  have hv : σ.symm ∘ v ∈ C.base := (C.equations _).mpr ⟨by rw [he C.pole C.denom]; exact (map_ne_zero σ.symm).mpr ha,
    fun p hp => by rw [he p (C.coeff p hp),hb _ hp,map_zero]⟩
  have hn := ((C.range_eq _).mp (C.range_pos.symm ▸ hv)).1
  exact hn (by simpa only [comp_apply,h,σ.symm_apply_apply] using hz)

structure Mark where
  x : C.X
  J : CoeffField
  [number : NumberField J]
  field_le : C.J ≤ J
  values : ∀ i, C.G.planeModel.F.pos (C.M.point x) i ∈ J

attribute [instance] Mark.number
variable {C} (B : C.Mark)

def Mark.center := C.G.planeModel.F.pos (C.M.point B.x)

theorem Mark.algebraic : C.M.AlgebraicPoint B.x :=
  C.M.algebraicPoint_of_chart (C.G.coord_ne _) fun i =>
    (Algebra.IsAlgebraic.isAlgebraic (R:=ℚ) (⟨_,B.values i.succ⟩ : B.J)).algHom B.J.val

theorem level_bound (m : ℕ) : ∃ t, ∀ n (C : PrescribedCurve n) (B : C.Mark), C.complexity ≤ m →
    ∀ (H : Type) [Group H] [Finite H] [TopologicalSpace H] [DiscreteTopology H]
      (ρ : C.M.LoopCompletion B.x →* H), Continuous ρ →
      ∃ K : C.arithmetic.KernelAt B.algebraic ρ, B.J ≤ K.field ∧
        finrank ℚ K.field ≤ (finrank ℚ B.J * m.factorial) * Nat.card ρ.range ^ t := by
  obtain ⟨t,ht⟩ := uniform_alphabet m
  refine ⟨t,?_⟩
  intro n C B hm H _ _ _ _ ρ hρ
  obtain ⟨T,hT,h₁,h₂,hd⟩ := field_of_invariant B.J C.P fun σ hσ z hz =>
    C.punctures_fixed σ (fun v hv => hσ v (B.field_le hv)) hz
  letI := hT
  have hp : C.P.card ≤ m := (le_max_left ..).trans hm
  have hb : Model.Defined T (C.G.planeMark B.x) := ⟨fun i => h₁ (B.values i),C.eqs,
    fun p hp e => h₁ (B.field_le (C.coeff p hp e)),C.range_eq⟩
  have hi := C.arithmetic.constants_of_defined B.algebraic h₂ hb
  obtain ⟨S,hS,hs,hn⟩ := ht n C hm B.x
  obtain ⟨K,hK,hk⟩ := C.arithmetic.kernel_of_parameters B.algebraic T h₂ hi hb hS hs ρ hρ
  refine ⟨K,h₁.trans ?_,hk.trans (Nat.mul_le_mul (hd.trans (Nat.mul_le_mul_left _ (Nat.factorial_le hp)))
    (Nat.pow_le_pow_right (Nat.card_pos) hn))⟩
  rintro _ ⟨b,hb,rfl⟩
  exact ⟨b,hK hb,rfl⟩

end PrescribedCurve
end
end ZilberPink.Coordinates
