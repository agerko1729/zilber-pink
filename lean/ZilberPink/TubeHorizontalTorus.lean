import ZilberPink.ABATorus
import ZilberPink.NFMonodromy
import ZilberPink.RealOrbitEquations
import ZilberPink.WeilTransport
import ZilberPink.HodgeDomain

/-! The torus in one Hodge fiber already tests fullness of the monodromy Lie algebra on the whole smooth base. -/

namespace ZilberPink.Coordinates

open Set Filter Function Matrix
open scoped Topology Matrix.Norms.Elementwise
noncomputable section

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}

variable {B C F T A : Mat r} {G : Set (Mat r)}

theorem torus_le_of_normalizer (hB : Polarized w a Q B) (hC : Polarized w a Q C)
    (ht : hodgeTorus w a B ⊆ G) (hn : T ∈ groupNormalizer G) (hr : T.map (starRingEnd ℂ) = T)
    (hf : ∀ p, step a C p = step a (T * B) p) :
    hodgeTorus w a C ⊆ G := by
  have h (p) : T.mulVec '' step a B p = step a C p := (columnSpace_mul _ _ _).symm.trans (hf p).symm
  rw [hodgeTorus_eq_range _ _ _ hC.basis]
  rintro _ ⟨⟨z,hz⟩,rfl⟩
  have he := hn.2 _ (ht (torusOperator_mem _ _ _ hB.basis hz))
  rw [←intertwine_torusOperator hB hC hr h z,mul_nonsing_inv_cancel_right _ _ (isUnit_iff_ne_zero.mpr hn.1)] at he
  exact he

theorem RationalGroup.torus_le_near_normalizer (hg : RationalGroup G)
    (hB : Polarized w a Q B) (ht : hodgeTorus w a B ⊆ G)
    (hF : F.det ≠ 0) (he : ∀ p, step a F p = step a B p) :
    ∀ᶠ A in 𝓝 F, ∀ C, Polarized w a Q C → (∀ p, step a A p = step a C p) →
      hodgeTorus w a C ⊆ groupNormalizer G → hodgeTorus w a C ⊆ G := by
  have hs : hodgeTorus w a B ⊆ groupNormalizer G := by
    intro T h
    have hT := ht h
    exact ⟨hg.det_ne hT,fun _ hA => hg.mul_mem _ (hg.mul_mem _ hT _ hA) _ (hg.inv_mem hT)⟩
  filter_upwards [hg.rational_groupNormalizer.eventually_real_orbit_of_containment hB hs hF he]
    with A hA C hC hstep hnorm
  obtain ⟨_,T,hT,hf⟩ := hA ⟨C,hC,hstep,hnorm⟩
  obtain ⟨hn,hr⟩ := JoinedIn.target_mem hT
  exact torus_le_of_normalizer hB hC ht hn hr fun p => (hstep p).symm.trans (hf p)

namespace Variation

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n : ℕ} {M : ProjectiveModel X n}
  (V : Variation M r) (hs : M.Smooth) (z : X)

theorem fullMonodromyLie_iff_torus_at :
    V.FullMonodromyLie hs z ↔ hodgeTorus V.weight V.label (V.H z z) ⊆ V.algebraicMonodromy z := by
  refine ⟨fun h => h.torus_le_at z,fun h => le_antisymm (V.lie_algebraicMonodromy_le hs z) ?_⟩
  apply lieSpace_mono (V.rational_genericGroup hs z) (V.rational_algebraicMonodromy z)
  letI := M.pathConnected_points
  obtain ⟨x,_,hm⟩ := (V.group_isGreatest (whole X)).1
  let γ := PathConnectedSpace.somePath (M.point x) (M.point z)
  let B := V.transportedFrame γ
  have he : V.genericGroup z = pointGroup V.weight V.label B.val :=
    (V.genericGroup_eq_transport hs hm γ).trans
      ((V.transportChange γ).pointGroup_eq (fun _ => (columnSpace_mul _ _ _).symm))
  obtain ⟨_,T,hT,hf⟩ := V.transportedFrame_mem_hodgeDomain hs γ
  obtain ⟨hn,hr⟩ := JoinedIn.target_mem hT
  rw [he]
  apply pointGroup_le _ _ _ (V.rational_algebraicMonodromy z)
  exact torus_le_of_normalizer (V.polarized z z (V.covers z)) (V.polarized_transportedFrame γ)
    h (V.normalMonodromy_smooth hs z hn) hr hf

end Variation

end
end ZilberPink.Coordinates
