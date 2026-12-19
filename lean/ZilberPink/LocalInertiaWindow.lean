import ZilberPink.FiniteTurnDomain
import ZilberPink.ACAIsometry

/-!
# A flag neighborhood controlling integral changes of marking
-/

namespace ZilberPink.Coordinates.PolarizedQuotient

open Set Filter
open scoped Topology

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}

structure FlagWindow (C : polarizedFrames w a Q) where
  W : Set (Mat r)
  isOpen : IsOpen W
  center : C.val ∈ W
  fixes : ∀ B ∈ W, ∀ D ∈ W, B ∈ polarizedFrames w a Q → D ∈ polarizedFrames w a Q →
    integralFlagTransports a Q Q B D ⊆ integralFlagTransports a Q Q C.val C.val

namespace FlagWindow

theorem exists_window (C : polarizedFrames w a Q) : Nonempty (FlagWindow C) := by
  obtain ⟨U,hU,T,hT,h⟩ := mem_nhds_prod_iff.mp (eventually_integralFlagTransports_subset C.property C.property)
  obtain ⟨W,hs,ho,hC⟩ := mem_nhds_iff.mp (inter_mem hU hT)
  exact ⟨⟨W,ho,hC,fun B hB D hD => h (a := (B,D)) ⟨(hs hB).1,(hs hD).2⟩⟩⟩

variable {C : polarizedFrames w a Q} (F : FlagWindow C)

def Admits (H : Mat r) (e : RationalChange r) : Prop :=
  ∃ B ∈ F.W, B.det ≠ 0 ∧ ∀ p, step a B p = e.l.mulVec '' step a H p

theorem eventually_admits {Y : Type*} [TopologicalSpace Y] {H A : Y → Mat r} {y : Y}
    (hc : ContinuousAt A y) (he : ∀ᶠ x in 𝓝 y, (A x).det ≠ 0 ∧ ∀ p, step a (A x) p = step a (H x) p)
    {e : RationalChange r} (ha : F.Admits (H y) e) : ∀ᶠ x in 𝓝 y, F.Admits (H x) e := by
  obtain ⟨B,hB,hdet,hf⟩ := ha
  let L := e.l * A y
  have hL : IsUnit L.det := isUnit_iff_ne_zero.mpr (by
    rw [show L = e.l * A y from rfl,Matrix.det_mul]
    exact mul_ne_zero e.det_left_ne_zero he.self_of_nhds.1)
  let D := fun x => e.l * A x * L⁻¹ * B
  have hD : D y = B := by change L * L⁻¹ * B = B;rw [Matrix.mul_nonsing_inv _ hL,one_mul]
  have hd : ContinuousAt D y := ((continuousAt_const.mul hc).mul continuousAt_const).mul continuousAt_const
  filter_upwards [hd.eventually (F.isOpen.eventually_mem (hD.symm ▸ hB)),he] with x hx hA
  refine ⟨D x,hx,?_,fun p => ?_⟩
  · simp only [D,Matrix.det_mul]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero e.det_left_ne_zero hA.1) (L.isUnit_nonsing_inv_det hL).ne_zero) hdet
  have hb : step a B p = step a L p := by rw [hf,← he.self_of_nhds.2];exact (columnSpace_mul ..).symm
  calc
    _ = (e.l * A x * L⁻¹).mulVec '' step a B p := columnSpace_mul ..
    _ = step a (e.l * A x * L⁻¹ * L) p := by rw [hb];exact (columnSpace_mul ..).symm
    _ = _ := by rw [mul_assoc,Matrix.nonsing_inv_mul _ hL,mul_one,← hA.2];exact columnSpace_mul ..

variable {Γ : Subgroup (RationalChange r)}
    (hQ : ∀ e ∈ Γ, ∀ v u, pairing Q (e.l.mulVec v) (e.l.mulVec u) = pairing Q v u)
    (hI : ∀ e ∈ Γ, e.integral)

include hQ hI in
theorem same_coset {H : Mat r} (hH : Polarized w a Q H) {e f : RationalChange r} (he : e ∈ Γ)
    (hf : f ∈ Γ) (ha : F.Admits H e) (hb : F.Admits H f) : e * f⁻¹ ∈ flagStabilizer Γ C := by
  obtain ⟨B,hB,hbdet,he'⟩ := ha
  obtain ⟨D,hD,hd,hf'⟩ := hb
  have hbe : B ∈ polarizedFrames w a Q :=
    ⟨hbdet,_,hH.transport_isometry e (hQ _ he),fun p => (he' p).trans (columnSpace_mul ..).symm⟩
  have hdf : D ∈ polarizedFrames w a Q :=
    ⟨hd,_,hH.transport_isometry f (hQ _ hf),fun p => (hf' p).trans (columnSpace_mul ..).symm⟩
  have hm := Γ.mul_mem he (Γ.inv_mem hf)
  have hc : e * f⁻¹ ∈ integralFlagTransports a Q Q D B := by
    refine ⟨hI _ hm,hQ _ hm,fun p => ?_⟩
    rw [hf',he',← RationalChange.comp_image,show (e * f⁻¹).comp f = e from inv_mul_cancel_right _ _]
  exact ⟨hm,(F.fixes D hD B hB hdf hbe hc).2.2⟩

end FlagWindow
end ZilberPink.Coordinates.PolarizedQuotient
