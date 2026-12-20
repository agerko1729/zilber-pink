import ZilberPink.NeatMarkerConnected
import ZilberPink.NeatMarkerSeed
import ZilberPink.NeatMarkerFour
import ZilberPink.MRTransport

/-! Monodromy remains in the real identity component on adding an independent elliptic summand. -/

namespace ZilberPink.Legendre.NeatMarker

open Coordinates HodgeSum
noncomputable section

variable {X : Type} [TopologicalSpace X] {n : ℕ} {M : ProjectiveModel X n}

private theorem principal_block {r s l : ℕ} {e : RationalChange r} {f : RationalChange s}
    {g : RationalChange (r+s)} (he : e.Principal l) (hf : f.Principal l)
    (hg : g.l = block e.l f.l) : g.Principal l := by
  obtain ⟨A,hA,hA'⟩ := he
  obtain ⟨B,hB,hB'⟩ := hf
  refine ⟨block A B,?_,?_⟩
  · rw [hg,← hA,← hB]
    exact block_map A B (Int.castRingHom ℂ)
  change (block A B).map (Int.castRingHom (ZMod l)) = 1
  rw [block_map,show A.map (Int.castRingHom (ZMod l)) = 1 from hA',
    show B.map (Int.castRingHom (ZMod l)) = 1 from hB',block_one]

/-- The real identity path can be taken in the group at the reference point. -/
def Controlled (W : WeightedVariation M 1) (z : X) : Prop :=
  ∀ e ∈ W.V.monodromyGroup z, e.Principal 4 ∧ e.l ∈ realIdentityGroup (W.V.markedGroup z z)

theorem Controlled.plus {W : WeightedVariation M 1} {z : X} (hW : Controlled W z)
    (A : Parameter M) {s : X → ℂ} (hc : Continuous (s ∘ M.value)) (he : ∀ x, A.f x = lam (s x))
    (hfree : FreeAxis (joint W.V.label (W.V.H z z) (slope (s z)))) :
    Controlled (A.weighted.plus W) z := by
  let t := slope (s z)
  have ht : t = (Patch.pick (A.f z)).value (A.f z) := by rw [he];rfl
  have hz : 0 < t.im := ht.symm ▸ (Patch.pick (A.f z)).positive_value (Patch.covers (A.nonzero z) (A.ne_one z))
  have hB : Polarized 1 W.V.label (W.V.Q z) (W.V.H z z) := by
    have h := W.V.polarized z z (W.V.covers z)
    rwa [W.weight] at h
  let H := rational_joint W.V.label hB.basis hz
  have hJ : (A.weighted.plus W).V.markedGroup z z = joint W.V.label (W.V.H z z) t := by rw [ht];rfl
  rintro _ ⟨γ,rfl⟩
  let e := A.variation.transportChange γ
  let f := W.V.transportChange γ
  have hL : e.Principal 4 := A.principal_four hc he z e ⟨γ,rfl⟩
  obtain ⟨hR,hr⟩ := hW f ⟨γ,rfl⟩
  have hT : ((A.weighted.plus W).V.transportChange γ).l = block e.l f.l :=
    A.variation.directSum_transport W.V W.weight.symm γ
  refine ⟨principal_block hL hR hT,?_⟩
  rw [hT,hJ]
  have hd : e.l.det = 1 := by
    have h := (pairing_isometry_iff UpperCharts.form UpperCharts.form e.l).mp (A.variation.transportChange_isometry γ)
    rw [← form_entry,h]
    simp [UpperCharts.form]
  have he' : e.l.map (starRingEnd ℂ) = e.l := by
    ext i j
    obtain ⟨v,hv⟩ := e.l_rat i j
    simp [← hv]
  rw [Variation.markedGroup,W.weight] at hr
  have h₁ := hfree.real H _ hd he'
  have h₂ := hfree.real_right hB hz hr (W.V.transportChange_isometry γ)
  simpa only [block_mul,one_mul,mul_one] using H.mul_mem_realIdentityGroup h₁ h₂

end
end ZilberPink.Legendre.NeatMarker
