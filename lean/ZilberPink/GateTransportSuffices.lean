import ZilberPink.GateTransportBand

/-!
# Arithmetic trace finiteness given the transport of one-digit measurements
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

namespace ProjectiveModel.CurveProjection.Arithmetic

open RiemannCover ZilberPink.Arithmetic Trace

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    {P : Finset ℂ} {G : M.CurveProjection P} (hG : G.Arithmetic) {x : X} (hx : M.AlgebraicPoint x)


open GaloisPacket Module
variable {V : Variation M r} {hG hx} (A : hG.WordFrame hx V)
namespace WordFrame

theorem finite_of_transport {θ : ℝ} {l : Ultrafilter ℝ}
    (hl : (l : Filter ℝ) ≤ atTop) (hθ : A.GoodWidth θ) (ht : A.DigitTransport θ l) :
    hG.FiniteTrace hx V := by
  by_contra! hi
  have hk : ¬ (range (fun g : hG.galoisGroup hx => coefficient A.state.full A.N.e ∘ A.N.α g⁻¹)).Finite := by
    rw [A.action,A.character,← finite_matrixOrbit_iff]
    exact hi
  obtain ⟨P⟩ := A.N.exists_pairSequence A.p A.state θ l A.index A.continuous A.gram hk hθ.1
    (by simpa only [count,Fintype.card_coe,Fintype.card_fin] using hθ.2) hl
  obtain ⟨B,⟨E⟩⟩ := ht P.a P.mem P.g P.t (P.candidate.mono fun _ h =>
    ⟨h.2.1,by simpa only [max_self,depth] using h.2.2.1⟩)
  have hr := Real.tendsto_log_atTop.mono_left hl
  have hz := vanishing_ratio_of_readings B (A.integral hG hx P.a)
    (P.candidate.mono fun _ h => ⟨h.1,h.2.1,h.2.2.2.1,h.2.2.2.2.1⟩) hr E.bounds
  let δ := θ/(2*Real.log 2)
  have hh : 0 < δ := div_pos hθ.1 (by positivity)
  obtain ⟨k,hk',hpos,hlt⟩ := (((width_large hθ.1).filter_mono hl).and
    ((hr.eventually (eventually_gt_atTop 0)).and (hz.eventually (gt_mem_nhds hh)))).exists
  exact (not_lt_of_ge hk'.2) ((div_lt_iff₀ hpos).mp hlt)

end WordFrame

variable {hs : M.Smooth} (D : V.MonodromySplit hs x)

theorem adjoint_of_digit_transport (S : hG.WordFrame hx D.moving.variation)
    {θ : ℝ} {l : Ultrafilter ℝ} (hl : (l : Filter ℝ) ≤ atTop)
    (hθ : S.GoodWidth θ) (ht : S.DigitTransport θ l) : hG.HasAdjoint hx D :=
  (hG.hasAdjoint_iff hx D).mpr (S.finite_of_transport hl hθ ht)


end ProjectiveModel.CurveProjection.Arithmetic

end
end ZilberPink.Coordinates
