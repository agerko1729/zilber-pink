import ZilberPink.NeatMarkerPlus
import ZilberPink.NeatMarkerOffsets
import ZilberPink.RestrictedLevelArithmetic

/-!
# Simultaneous principal level for an enlarged weight-one system

Independence is needed only at the reference point. Each elliptic
factor has principal monodromy from its two global square roots.
-/

namespace ZilberPink.Legendre.NeatMarker

open Coordinates
noncomputable section

variable {B : ModelObj} {ι : Type} (W : WeightedVariation B.M 1) (A : ι → Parameter B.M)
    (g : ι → B.X → ℂ) (z : B.X)
    (hc : ∀ i, Continuous (g i ∘ B.M.value)) (he : ∀ i x, (A i).f x = lam (g i x))

include hc he in
theorem controlled_pack (hw : Controlled W z) (L : List ι)
    (h : Good (L.map (fun i => g i z)) (seed W z)) : Controlled (pack W A L) z := by
  induction L with
  | nil => rwa [pack_nil]
  | cons i L ih =>
    rw [pack_cons]
    obtain ⟨h₁,h₂⟩ := h
    apply (ih h₁).plus (A i) (hc i) (he i)
    rw [← seed_pack W A (fun j => g j z) z (fun j => he j z) L] at h₂
    exact h₂

theorem Controlled.monodromy {W : WeightedVariation B.M 1} {z : B.X} (h : Controlled W z) :
    W.V.monodromyGroup z ≤ W.V.connectedPrincipalGroup B.smooth z 4 := by
  intro e he'
  obtain ⟨hp,hr⟩ := h e he'
  have hi : e.integral := by
    obtain ⟨γ,rfl⟩ := he'
    exact W.V.transportChange_integral γ
  have hg : W.V.markedGroup z z ⊆ W.V.genericGroup z :=
    pointGroup_le _ _ _ (W.V.rational_genericGroup B.smooth z) (W.V.torus_subset_genericGroup z)
  exact (W.V.mem_connectedPrincipalGroup B.smooth z 4 e).mpr
    ⟨hi,JoinedIn.mono hr (fun _ ht => ⟨hg ht.1,ht.2⟩),hp⟩

include hc he in
theorem monodromy_le [Fintype ι] (hgood : Good (Finset.univ.toList.map (fun i => g i z)) (seed W z))
    (hmax : W.V.genericGroup z = W.V.markedGroup z z)
    (hmono : W.V.monodromyGroup z ≤ W.V.connectedPrincipalGroup B.smooth z 4) :
    (enlarge W A).V.monodromyGroup z ≤ (enlarge W A).V.connectedPrincipalGroup B.smooth z 4 := by
  have hw : Controlled W z := by
    intro e h
    obtain ⟨_,hr,hp⟩ := (W.V.mem_connectedPrincipalGroup B.smooth z 4 e).mp (hmono h)
    exact ⟨hp,hmax ▸ hr⟩
  exact (controlled_pack W A g z hc he hw Finset.univ.toList hgood).monodromy

end
end ZilberPink.Legendre.NeatMarker
