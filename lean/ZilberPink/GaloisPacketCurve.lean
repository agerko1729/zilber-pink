import ZilberPink.GaloisPacketLogarithm
import ZilberPink.GaloisPacketSubstitution
import ZilberPink.GaloisPacketExtension
import ZilberPink.ArithmeticTraceCurve

namespace ZilberPink.Coordinates.ProjectiveModel.CurveProjection.Arithmetic

open Set Function Module Filter Trace GaloisPacket
open scoped Topology
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    {P : Finset ℂ} {G : M.CurveProjection P} (hG : G.Arithmetic) {z : X} (hz : M.AlgebraicPoint z)
    (V : Variation M r)

/-- Failure of arithmetic trace finiteness forces two distinct packets at all
sufficiently large scales, with the same initial field and marking throughout. -/
theorem packets_of_infinite_trace (hr : 0 < r) (B : SubfieldQ) [FiniteDimensional ℚ B]
    (hinf : ¬ hG.FiniteTrace hz V) :
    ∃ (U T : Finset (M.Loops z)) (d : ℕ)
      (N : Markings (M.Loops z) (M.LoopCompletion z) U (Fin d) T (hG.galoisGroup hz))
      (x : N.State) (E : SubfieldQ) (p : E.fixingSubgroup →* N.kernel),
      d ≤ r*r ∧ N.ι = eta _ ∧ N.u = Subtype.val ∧ N.α = hG.galoisAction hz ∧
      coefficient x.full N.e = dyadicCharacter (V.integerPiMatrices z) ∧
      (Trace.gram (N.ordinary x) N.w N.b).det ≠ 0 ∧ FiniteDimensional ℚ E ∧ B ≤ E ∧
      (∀ g, hG.inclusion hz (p g).val = g.val) ∧ (N.kernel.subtype.comp p).range.FiniteIndex ∧
      (∀ a, Continuous (fun g => N.α (p g).val (N.ι a))) ∧
      ∀ (θ h ε : ℝ), 0 < θ → 2 * ((U.card * d^2 + d : ℕ) : ℝ)*θ < 1 → 0 ≤ h → 0 < ε →
        ∀ᶠ k : ℝ in atTop, ∃ a ∈ tests N.u N.w, ∃ (g : E.fixingSubgroup) (t : ℕ)
          (A : N.PacketField p x (t+width θ k)),
          N.Candidate (fun _ => p) x a (width θ) (width θ) k g t ∧
          ∀ (L : SubfieldQ) [FiniteDimensional ℚ L] (hL : A.K ≤ L),
            Disjoint (packet hL 1) (packet hL g.val) ∧
            mass (packet hL 1) = mass (packet hL g.val) ∧
            (1+h+Real.log k+(t+width θ k : ℕ))/(mass (packet hL 1)*k) < ε := by
  classical
  let hs := G.smooth.smooth
  haveI := hG.compactSpace_galoisGroup hz
  obtain ⟨D⟩ := V.squareSpan_smooth hs z
  obtain ⟨C,i,_,hi⟩ := D.exists_orderBasis_first hr
  obtain ⟨S,hS,hf⟩ := Group.fg_iff.mp (M.fundamental_fg hs (M.point z))
  let U := hf.toFinset
  have hu : Subgroup.closure (range (Subtype.val : U → M.Loops z)) = ⊤ := by simpa [U] using hS
  obtain ⟨T,N,x,hι,hu',hα,he,_,hd,hχ,_,_⟩ := D.exists_rectangle_criterion C hi _ hu
    (hG.galoisAction hz) (hG.continuous_galoisAction_apply hz)
  rw [← he] at hχ
  have ht : ¬ (range (fun g : hG.galoisGroup hz => coefficient x.full N.e ∘ N.α g⁻¹)).Finite := by
    rw [hα,hχ,← finite_matrixOrbit_iff]
    exact hinf
  have hc (a : M.Loops z) : Continuous (fun g => N.α g (N.ι a)) := by
    rw [hα]
    exact (hG.continuous_galoisAction hz).comp (f := fun g : hG.galoisGroup hz => (g,N.ι a))
      (continuous_id.prodMk continuous_const)
  have ho := (RiemannCover.isOpen_galoisGroup hG.punctures (hG.planePoint_algebraic hz)).isOpenMap_subtype_val
  obtain ⟨E,p,hE,hB,hep,hp,ha⟩ := N.exists_packet_substitution (hG.inclusion hz)
    (Subtype.val_injective.comp Subtype.val_injective) (continuous_subtype_val.comp continuous_subtype_val)
    hc (ho.comp (hG.isOpen_galoisGroup hz).isOpenMap_subtype_val) B
  letI := hE
  refine ⟨U,T,D.s,N,x,E,p,D.rank_le_square,hι,hu',hα,hχ,hd,hE,hB,hep,hp,ha,?_⟩
  intro θ h ε hθ hb hh hε
  exact N.log_packets_of_infinite p x hp ha hd ht hθ (by simpa only [Fintype.card_coe,Fintype.card_fin] using hb) hh hε

end
end ZilberPink.Coordinates.ProjectiveModel.CurveProjection.Arithmetic
