import ZilberPink.PermutedDerivBracket
import ZilberPink.PermutedSpinDefs
import ZilberPink.YRFrozenLie
import ZilberPink.GaugeRigidityGalois

/-!
# Restricting the discrepancy to a moving ideal

The coordinate action of each inner derivation preserves
every ideal. On an invariant subspace the projection is
multiplicative. Perfectness therefore gives zero trace
on each such subspace separately.
-/

namespace ZilberPink.Coordinates.MTQuotient

open Matrix Set
variable {r k : ℕ} (L : MTQuotient r k)

theorem l_mul_of_invariant (A B : Mat r)
    (h : MapsTo B.mulVec L.sectionMap.mulVecLin.range L.sectionMap.mulVecLin.range) :
    L.l (A * B) = L.l A * L.l B := by
  have he : L.sectionMap * L.l B = B * L.sectionMap := by
    apply ext_iff_mulVec.mpr
    intro u
    obtain ⟨v,hv⟩ := h (show L.sectionMap.mulVec u ∈ L.sectionMap.mulVecLin.range from ⟨u,rfl⟩)
    change L.sectionMap.mulVec v = B.mulVec (L.sectionMap.mulVec u) at hv
    simp only [l_apply,← mulVec_mulVec,← hv]
    rw [mulVec_mulVec v,L.right_inv,one_mulVec]
  rw [l_apply,l_apply]
  simp only [Matrix.mul_assoc,he]

theorem trace_of_derived {G : Set (Mat r)}
    (h : ∀ A ∈ lie G, MapsTo A.mulVec L.sectionMap.mulVecLin.range L.sectionMap.mulVecLin.range)
    {T : Mat r} (ht : T ∈ derivedSpan G) : (L.l T).trace = 0 := by
  have hl : derivedSpan G ≤ ((traceLinearMap (Fin k) ℂ ℂ).comp L.l).ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨A,hA,B,hB,rfl⟩
    change (L.l (A * B - B * A)).trace = 0
    rw [map_sub,L.l_mul_of_invariant A B (h B hB),L.l_mul_of_invariant B A (h A hA),
      trace_sub,trace_mul_comm,sub_self]
  exact hl ht

end ZilberPink.Coordinates.MTQuotient

namespace ZilberPink.Fuchsian.SpinSquare.Permuted.Block

open Set Matrix Coordinates Filter PlaneVariation AffineLine
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {P : Finset ℂ} {w : Space P} {s : ℕ} {W : Variation (model P) s}
    {hW : (model P).Smooth} (D : W.MonodromySplit hW w) (L : Block D.s)
    {I : LieIdeal ℂ (D.movingLie ℂ)} (hL : L.image = D.idealCoordinates I)
    {A : ℂ → Mat D.s} {C : Realization D.moving.variation A} {b : StructureMatrices D.s}

include hL in
theorem traceless_inner (u : Vec D.s) : L.Traceless (D.E.adjointMap ℂ u) := by
  have hm (T : Mat D.s) (hT : T ∈ lie (D.moving.variation.algebraicMonodromy w)) :
      MapsTo T.mulVec L.image L.image := by
    change T ∈ lieSpace (D.moving.variation.rational_algebraicMonodromy w) at hT
    rw [← D.adjointMap_range] at hT
    obtain ⟨v,rfl⟩ := hT
    rw [hL]
    intro y hy
    change D.movingLieEquiv ℂ ((D.E.adjointMap ℂ v).mulVec y) ∈ I
    rw [D.E.adjoint_mulVec,D.movingLieEquiv_br]
    exact I.lie_mem hy
  have ha := D.adjointMap_mem_monodromyLie u
  refine ⟨hm _ ha,L.proj.trace_of_derived hm ?_⟩
  rw [(D.moving.variation.monodromy_ideal hW w).2.2]
  exact ha

include hL in
theorem traceless_discrepancy (hb : ∀ j, Regular P (b j))
    (he : ∀ x u v, C.bracket (D.E.br ℂ) x u v = ∑ j, u j • ((b j (coord x)).mulVec v))
    {δ : ArithmeticDerivation} {i : Space P} {x : ℂ} {B : ℂ → Mat D.s}
    (hx : x ∉ P) (hg : ∀ᶠ t in 𝓝 x, Agrees C i t) (hk : ∀ᶠ t in 𝓝 x, Sample δ (C.C i) B t) :
    ∀ᶠ t in 𝓝 x, L.Traceless (discrepancy δ (C.C i) B t - discrepancy δ (C.C i) B x) := by
  filter_upwards [inner_discrepancy D hb he hx hg hk] with t ht
  obtain ⟨u,hu⟩ := ht.exists
  rw [← hu]
  exact traceless_inner D L hL u

end
end ZilberPink.Fuchsian.SpinSquare.Permuted.Block
