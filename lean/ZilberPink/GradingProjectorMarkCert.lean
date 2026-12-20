import ZilberPink.GradingProjectorMarkLie
import ZilberPink.GradingProjectorMarkEnd
import ZilberPink.GradingProjectorCert

/-! One integral denominator works at every point of each irreducible closed input. -/

namespace ZilberPink.Coordinates.GradingProjector

open Matrix Set Function Filter
open scoped Topology
noncomputable section

open EndHodge
variable {B : ModelObj} {r : ℕ} (V : Variation B.M r) {Y : Subvariety B.X} {z x : B.X}

/-- Any clearing denominator for a projector in a maximal marking works at
all points, including singular points and points with a smaller group. -/
theorem cert_of_clears (hz : z ∈ (Y : Set B.X)) (hm : V.dimPointLie z = V.data.g Y)
    (P : Projector (form (V.Q z)) (subspace (V.pointLieSpace z)))
    {d : ℤ} (hd : d ≠ 0) (hi : FixedSpan.Integral ((d:ℂ) • P.val))
    (hx : x ∈ (Y : Set B.X)) : Cert V x d.natAbs (V.data.a Y) := by
  obtain ⟨e,R,he,hQ,heq,hr,hc,hg,hk⟩ := exists_marked_lie V B.smooth hz hm hx
  obtain ⟨P',_,hP⟩ := P.exists_marked he (V.polarized z z (V.covers z)).nondegenerate
    (V.polarized x x (V.covers x)).nondegenerate hQ heq
  exact ⟨R,P',hr,hc,hg,hk.le,d,hd,le_rfl,hP d hi⟩

theorem uniform_cert (Y : Subvariety B.X) :
    ∃ N : ℕ, ∀ x ∈ (Y : Set B.X), Cert V x N (V.data.a Y) := by
  obtain ⟨z,hz,hm⟩ := (V.group_isGreatest Y).1
  have hB := V.polarized z z (V.covers z)
  let hG := V.markedGroup_rational (V.covers z)
  obtain ⟨P,_⟩ := exists_projector_lie hB (GradingLie.rational_lie hG) (GradingLie.closed_lie hG)
    (grade_mem_lie _ _ _ hB.basis)
  obtain ⟨d,hd,hi⟩ := P.clears
  exact ⟨d.natAbs,fun _ hx => cert_of_clears V hz hm P hd hi hx⟩

end
end ZilberPink.Coordinates.GradingProjector
