import ZilberPink.PointCentralizer
import ZilberPink.StabilizerRegular
import ZilberPink.HodgeQuotient
import ZilberPink.GenericDomain

/-!
# Moving nearby flags with prescribed stabilizers

Inside a rational group one can restrict to the centralizer
of the stabilizer at the reference flag. Its real identity
orbit reaches all sufficiently close flags whose Hodge torus
is contained in the original group and which retain every
element of that stabilizer.
-/

namespace ZilberPink.Coordinates

open Set Filter PolarizedQuotient
open scoped Topology

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}
  {Γ : Subgroup (RationalChange r)} {G H : Set (Mat r)}

theorem realIdentityGroup_mono (h : G ⊆ H) : realIdentityGroup G ⊆ realIdentityGroup H :=
  fun _ ht => JoinedIn.mono ht fun _ hs => ⟨h hs.1, hs.2⟩

theorem RationalGroup.eventually_stabilizer_transport (hG : RationalGroup G)
    (hQ : ∀ e ∈ Γ, ∀ v u, pairing Q (e.l.mulVec v) (e.l.mulVec u) = pairing Q v u)
    {B : polarizedFrames w a Q} (hB : B ∈ containmentLocus w a Q G) :
    ∀ᶠ C in 𝓝 B, C ∈ containmentLocus w a Q G → flagStabilizer Γ B ≤ flagStabilizer Γ C →
      ∃ T ∈ realIdentityGroup G, (∀ e ∈ flagStabilizer Γ B, Commute T e.l) ∧
        ∀ p, step a C.val p = step a (T * B.val) p := by
  let H := {T ∈ G | ∀ e ∈ flagStabilizer Γ B, Commute T e.l}
  have hH : RationalGroup H := hG.centralizer (flagStabilizer Γ B)
  have hsub {C : polarizedFrames w a Q} (hc : C ∈ containmentLocus w a Q G)
      (hs : flagStabilizer Γ B ≤ flagStabilizer Γ C) : C ∈ containmentLocus w a Q H := by
    obtain ⟨A, ha, he, ht⟩ := hc
    refine ⟨A, ha, he, fun T hT => ⟨ht hT, fun e hm => ?_⟩⟩
    exact ((mem_flagStabilizer_iff_commute hQ ha he e).mp (hs hm)).2 T (torus_le_pointGroup w a A hT)
  filter_upwards [hH.eventually_same_real_orbit (hsub hB le_rfl)] with C h hc hs
  obtain ⟨_, T, hT, he⟩ := h (hsub hc hs)
  exact ⟨T, realIdentityGroup_mono (show H ⊆ G from fun _ h => h.1) hT, (realIdentityGroup_subset hT).2, he⟩

namespace Variation

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n : ℕ}
  {M : ProjectiveModel X n} (V : Variation M r) {z : X}

theorem eventually_stabilizer_transport (hs : M.Smooth)
    (hQ : ∀ e ∈ Γ, ∀ v u, pairing (V.Q z) (e.l.mulVec v) (e.l.mulVec u) = pairing (V.Q z) v u)
    (B : V.hodgeDomain z) :
    ∀ᶠ C in 𝓝 B, flagStabilizer Γ B.val ≤ flagStabilizer Γ C.val →
      ∃ T ∈ realIdentityGroup (V.genericGroup z), (∀ e ∈ flagStabilizer Γ B.val, Commute T e.l) ∧
        ∀ p, step V.label C.val.val p = step V.label (T * B.val.val) p := by
  have hG := V.rational_genericGroup hs z
  have h := hG.genericDomain_subset_containmentLocus (V.polarized z z (V.covers z)) (V.torus_subset_genericGroup z)
  filter_upwards [(continuous_subtype_val.tendsto B).eventually
    (hG.eventually_stabilizer_transport hQ (h B.property))] with C hc he
  exact hc (h C.property) he

theorem eventually_regular_univ_iff_of_stabilizer_eq (hs : M.Smooth)
    (hQ : ∀ e ∈ Γ, ∀ v u, pairing (V.Q z) (e.l.mulVec v) (e.l.mulVec u) = pairing (V.Q z) v u)
    (hI : ∀ e ∈ Γ, e.integral) (hN : ∀ e ∈ Γ, MapsTo e.act (V.genericGroup z) (V.genericGroup z))
    (B : V.hodgeDomain z) :
    ∀ᶠ C in 𝓝 B, flagStabilizer Γ B.val = flagStabilizer Γ C.val → ∀ k,
      DomainQuotient.Regular univ (DomainQuotient.project (Γ := Γ) B) k ↔
      DomainQuotient.Regular univ (DomainQuotient.project (Γ := Γ) C) k := by
  filter_upwards [V.eventually_stabilizer_transport hs hQ B] with C h he k
  obtain ⟨T, ht, hc, hf⟩ := h he.le
  exact V.regular_univ_iff_of_transport hs hQ hI (V.hodgeDomain_locallySaturated hQ hN hs) he ht hc hf k

end Variation
end ZilberPink.Coordinates
