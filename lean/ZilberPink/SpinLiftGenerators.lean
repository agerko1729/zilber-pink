import ZilberPink.SpinLiftLattice
import ZilberPink.SpinLiftForm
import ZilberPink.ReferenceLattice

/-!
# From rational square traces on generators to a split integral marking
-/

namespace ZilberPink.Fuchsian.SpinSquare

open Matrix Coordinates Set Function
noncomputable section

variable {X : Type} [TopologicalSpace X] {n : ℕ} {M : ProjectiveModel X n}
    (V : Variation M 3) {z : X}

theorem exists_split_lattice (hq : Isotropic (V.Q z)) {S : Set (RationalChange 3)}
    (hg : Subgroup.closure S = V.monodromyGroup z) (ht : ∀ g ∈ S, TraceSquare g.l) :
    ∃ D : V.ReferenceLattice z, SplitForm (D.e.pushPairing D.Q) := by
  have hB := V.polarized z z (V.covers z)
  obtain ⟨e,he⟩ := hq.coordinates hB.symmetric_three hB.nondegenerate
  let K := squareChange.range.comap (twistChange.comp (MulAut.conj e).toMonoidHom)
  have hi (g : RationalChange 3) (h : g ∈ V.monodromyGroup z) : g.integral := by
    obtain ⟨γ,rfl⟩ := h
    exact V.transportChange_integral γ
  have hh : V.monodromyGroup z ≤ K := by
    rw [←hg]
    refine (Subgroup.closure_le _).mpr fun g h => ?_
    have hu : g ∈ V.monodromyGroup z := hg ▸ Subgroup.subset_closure h
    have hp : ∀ v, pairing (V.Q z) (g.l.mulVec v) (g.l.mulVec v) = pairing (V.Q z) v v := by
      obtain ⟨γ,rfl⟩ := hu
      exact fun v => V.transportChange_isometry γ v v
    have hd : (e.act g.l).det^2 = 1 := by rw [e.det_act,g.det_sq_of_integral (hi g hu)]
    exact TraceSquare.lift (A:=e*g*e⁻¹) ((ht g h).act e) (he.standard hp) hd
  obtain ⟨f,hf⟩ := exists_integral_basis e
  let D := V.referenceLattice z (squareChange f * e) (fun g h => hf g (hi g h) (hh h))
  exact ⟨D,he.squareChange f⟩

end
end ZilberPink.Fuchsian.SpinSquare
