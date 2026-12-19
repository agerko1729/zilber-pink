import ZilberPink.EnergyPathOrbit
import ZilberPink.Energy.Schreier
import ZilberPink.Energy.Lifting

/-!
# A finite orbit criterion for actual coverings

Test loops of length less than twice the size of
the comparison orbit. If the lifts close every
time the comparison lifts close, the orbit on the
source covering is finite as well.
-/

namespace ZilberPink.PathCover

open Set

variable {U Ω Y : Type*} [TopologicalSpace U] [TopologicalSpace Ω] [TopologicalSpace Y]
  {π : Ω → U} (hc : IsCoveringMap π) {σ : Y → U} (hσ : IsCoveringMap σ) {w : U}

theorem finite_reachedFiber_of_short (u : π ⁻¹' {w}) (y : σ ⁻¹' {w})
    {S : Set (FundamentalGroup U w)} (hgen : Submonoid.closure S = ⊤) (hinv : ∀ g ∈ S, g⁻¹ ∈ S)
    (hfin : (reachedFiber σ y.val).Finite)
    (htest : ∀ v : List (FundamentalGroup U w), (∀ a ∈ v, a ∈ S) →
      v.length < 2 * (reachedFiber σ y.val).ncard →
        hσ.monodromy v.prod.toPath y = y → hc.monodromy v.prod.toPath u = u) :
    (reachedFiber π u.val).Finite ∧ (reachedFiber π u.val).ncard ≤ (reachedFiber σ y.val).ncard := by
  letI := basedFiberAction hc w
  letI := basedFiberAction hσ w
  let G := FundamentalGroup U w
  have hfo : (MulAction.orbit G y).Finite := by
    rw [← orbit_eq_reachedFiber hσ y] at hfin
    exact hfin.of_finite_image Subtype.val_injective.injOn
  have h : MulAction.stabilizer G y ≤ MulAction.stabilizer G u := by
    rw [← Energy.shortLoops_generate S y hfo hgen hinv,Subgroup.closure_le]
    rintro g ⟨hy,v,hv,hl,rfl⟩
    rw [orbit_ncard_reachedFiber hσ y] at hl
    exact htest v hv hl hy
  obtain ⟨hf,hn⟩ := Energy.finite_orbit_of_stabilizer hfo h
  refine ⟨?_,?_⟩
  · rw [← orbit_eq_reachedFiber hc u]
    exact hf.image Subtype.val
  · rw [← orbit_ncard_reachedFiber hc u,← orbit_ncard_reachedFiber hσ y]
    exact hn

end ZilberPink.PathCover
