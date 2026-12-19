import ZilberPink.LocalInertiaWindow

/-!
# Continuation inside a neighborhood of one period

Along any path projecting into this neighborhood, changes
of marking that bring the flag near its center differ by
elements of the same finite stabilizer.
-/

namespace ZilberPink.Coordinates.PolarizedQuotient.FlagWindow

open Set Filter
open scoped Topology

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}
    {C : polarizedFrames w a Q} (F : FlagWindow C) {Γ : Subgroup (RationalChange r)}
    (hQ : ∀ e ∈ Γ, ∀ v u, pairing Q (e.l.mulVec v) (e.l.mulVec u) = pairing Q v u)
    (hI : ∀ e ∈ Γ, e.integral)

def region (Γ : Subgroup (RationalChange r)) : Set (PolarizedQuotient w a Q Γ) :=
  PolarizedQuotient.mk Γ '' (Subtype.val ⁻¹' F.W)

include hQ in
theorem region_mem : F.region Γ ∈ 𝓝 (PolarizedQuotient.mk Γ C) :=
  ((isOpenQuotientMap Γ hQ).isOpenMap _ (F.isOpen.preimage continuous_subtype_val)).mem_nhds
    ⟨C,F.center,rfl⟩

theorem exists_admits {B : polarizedFrames w a Q} (h : PolarizedQuotient.mk Γ B ∈ F.region Γ) :
    ∃ e ∈ Γ, F.Admits B.val e := by
  obtain ⟨D,hD,he⟩ := h
  obtain ⟨e,hg,h⟩ := (mk_eq_iff Γ B D).mp he.symm
  exact ⟨e,hg,D.val,hD,D.property.1,h⟩

private theorem coset_trans {G : Type*} [Group G] (K : Subgroup G) {x y z : G}
    (h : x * y⁻¹ ∈ K) (h' : y * z⁻¹ ∈ K) : x * z⁻¹ ∈ K := by
  simpa only [mul_assoc,inv_mul_cancel_left] using K.mul_mem h h'

include hQ hI in
theorem coset_of_preconnected {Y : Type*} [TopologicalSpace Y] [PreconnectedSpace Y] (H : Y → Mat r)
    (hh : ∀ t, Polarized w a Q (H t)) (ht : ∀ t, PolarizedQuotient.mk Γ ⟨H t,(hh t).mem_polarizedFrames⟩ ∈ F.region Γ)
    (hl : ∀ t, ∃ A : Y → Mat r, ContinuousAt A t ∧
      ∀ᶠ u in 𝓝 t, (A u).det ≠ 0 ∧ ∀ p, step a (A u) p = step a (H u) p)
    {s t : Y} {e f : RationalChange r} (he : e ∈ Γ) (hf : f ∈ Γ)
    (hs : F.Admits (H s) e) (ht' : F.Admits (H t) f) : e * f⁻¹ ∈ flagStabilizer Γ C := by
  let K := flagStabilizer Γ C
  choose b hb hfit using fun t => F.exists_admits (ht t)
  have hc : IsLocallyConstant (fun u => b u * f⁻¹ ∈ K) := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro u
    obtain ⟨A,hA,ha⟩ := hl u
    filter_upwards [F.eventually_admits hA ha (hfit u)] with v hv
    exact propext ⟨coset_trans K (F.same_coset hQ hI (hh v) (hb u) (hb v) hv (hfit v)),
      coset_trans K (F.same_coset hQ hI (hh v) (hb v) (hb u) (hfit v) hv)⟩
  have h₁ := F.same_coset hQ hI (hh t) (hb t) hf (hfit t) ht'
  have h₂ := F.same_coset hQ hI (hh s) he (hb s) hs (hfit s)
  exact coset_trans K h₂ ((hc.apply_eq_of_preconnectedSpace s t).mpr h₁)

theorem admits_mul {e f : RationalChange r} {A B : Mat r} (ha : F.Admits A e)
    (he : f.l * B = A) : F.Admits B (e*f) := by
  obtain ⟨D,hD,hd,h⟩ := ha
  refine ⟨D,hD,hd,fun p => ?_⟩
  rw [h,← he,show step a (f.l * B) p = f.l.mulVec '' step a B p from columnSpace_mul ..]
  exact (RationalChange.comp_image ..).symm

end ZilberPink.Coordinates.PolarizedQuotient.FlagWindow
