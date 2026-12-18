import ZilberPink.ChosenQuotient
import ZilberPink.IntegralFlags
import ZilberPink.PolarizedOrbit

/-!
# A Hausdorff quotient of polarized flags

Use the quotient topology from the polarized filtration frames.
The projection is open for any subgroup of rational isometries.
Integrality makes the equivalence relation closed even when a
flag has nontrivial stabilizers. No analytic structure is imposed.
-/

namespace ZilberPink.Coordinates

open Set Filter
open scoped Topology

variable {r : ℕ}

/-- Forget the polarization and take the class of the flag. -/
def polarizedClass {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}
    (Γ : Subgroup (RationalChange r)) (B : polarizedFrames w a Q) : FlagQuotient a Γ :=
  flagClass a Γ ⟨B.val, B.property.1⟩

/-- The quotient of polarized frames, with the quotient topology. -/
abbrev PolarizedQuotient (w : ℤ) (a : Fin r → ℤ) (Q : Matrix (Fin r) (Fin r) ℚ)
    (Γ : Subgroup (RationalChange r)) :=
  Quotient (Setoid.ker (polarizedClass (w := w) (a := a) (Q := Q) Γ))

namespace PolarizedQuotient

variable {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ} (Γ : Subgroup (RationalChange r))

def mk (B : polarizedFrames w a Q) : PolarizedQuotient w a Q Γ := Quotient.mk _ B

def forget : PolarizedQuotient w a Q Γ → FlagQuotient a Γ :=
  Quotient.lift (polarizedClass Γ) (fun _ _ h => h)

@[simp] theorem forget_mk (B : polarizedFrames w a Q) : forget Γ (mk Γ B) = polarizedClass Γ B := rfl

theorem forget_injective : Function.Injective (forget (w := w) (a := a) (Q := Q) Γ) := by
  intro x y h
  obtain ⟨B, rfl⟩ := Quotient.exists_rep x
  obtain ⟨D, rfl⟩ := Quotient.exists_rep y
  exact Quotient.sound h

theorem mk_eq_iff (B D : polarizedFrames w a Q) :
    mk Γ B = mk Γ D ↔ ∃ e ∈ Γ, ∀ p, step a D.val p = e.l.mulVec '' step a B.val p := by
  rw [← (forget_injective Γ).eq_iff, forget_mk, forget_mk, polarizedClass, polarizedClass, flagClass_eq_iff]

variable (hQ : ∀ e ∈ Γ, ∀ v u, pairing Q (e.l.mulVec v) (e.l.mulVec u) = pairing Q v u)
    (hI : ∀ e ∈ Γ, e.integral)

include hQ hI in
theorem isClosed_relation :
    IsClosed {t : polarizedFrames w a Q × polarizedFrames w a Q | mk Γ t.1 = mk Γ t.2} := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  rintro ⟨B, D⟩ h
  have hc : Continuous (fun t : polarizedFrames w a Q × polarizedFrames w a Q => (t.1.val, t.2.val)) :=
    (continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd)
  filter_upwards [(hc.tendsto (B, D)).eventually
    (eventually_integralFlagTransports_subset B.property D.property)] with t ht he
  obtain ⟨e, he, hf⟩ := (mk_eq_iff Γ _ _).mp he
  have hm : e ∈ integralFlagTransports a Q Q B.val D.val :=
    ht t.1.property t.2.property ⟨hI e he, hQ e he, fun p => (hf p).symm⟩
  exact h ((mk_eq_iff Γ B D).mpr ⟨e, he, fun p => (hm.2.2 p).symm⟩)

include hQ in
private theorem exists_move (B D : polarizedFrames w a Q) (h : mk Γ B = mk Γ D) :
    ∃ f : polarizedFrames w a Q → polarizedFrames w a Q, Continuous f ∧ f B = D ∧
      ∀ T, mk Γ T = mk Γ (f T) := by
  obtain ⟨e, he, hf⟩ := (mk_eq_iff Γ B D).mp h
  have hr : e.l.map (starRingEnd ℂ) = e.l := by
    ext i j
    obtain ⟨q, hq⟩ := e.l_rat i j
    simp [← hq]
  let L := e.l * B.val
  have hL : IsUnit L.det := by
    rw [show L = e.l * B.val from rfl, Matrix.det_mul]
    exact isUnit_iff_ne_zero.mpr (mul_ne_zero e.det_left_ne_zero B.property.1)
  let g := fun T : polarizedFrames w a Q => (e.l * T.val * L⁻¹) * D.val
  have hg (T : polarizedFrames w a Q) (p : ℤ) : step a (g T) p = e.l.mulVec '' step a T.val p := by
    have hd : step a D.val p = step a L p := (hf p).trans (columnSpace_mul _ _ _).symm
    calc
      _ = (e.l * T.val * L⁻¹).mulVec '' step a D.val p := columnSpace_mul _ _ _
      _ = step a ((e.l * T.val * L⁻¹) * L) p := by rw [hd]; exact (columnSpace_mul _ _ _).symm
      _ = _ := by rw [mul_assoc, Matrix.nonsing_inv_mul _ hL, mul_one]; exact columnSpace_mul _ _ _
  have hm (T : polarizedFrames w a Q) : g T ∈ polarizedFrames w a Q := by
    obtain ⟨ht, H, hH, hT⟩ := T.property
    have hp := hH.of_positive_similitude e.det_left_ne_zero hr
      ⟨1, zero_lt_one, fun v u => by simpa using hQ e he v u⟩
    refine ⟨?_, e.l * H, hp, fun p => ?_⟩
    · simp only [g, Matrix.det_mul]
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero e.det_left_ne_zero ht)
        (L.isUnit_nonsing_inv_det hL).ne_zero) D.property.1
    · rw [hg, hT]
      exact (columnSpace_mul _ _ _).symm
  have hc : Continuous g := ((continuous_const.mul continuous_subtype_val).mul continuous_const).mul continuous_const
  refine ⟨fun T => ⟨g T, hm T⟩, hc.subtype_mk _, Subtype.ext ?_, fun T => (mk_eq_iff Γ _ _).mpr ⟨e, he, hg T⟩⟩
  change (L * L⁻¹) * D.val = D.val
  rw [Matrix.mul_nonsing_inv _ hL, one_mul]

include hQ in
theorem isOpenQuotientMap : IsOpenQuotientMap (mk (w := w) (a := a) (Q := Q) Γ) := by
  have h : Topology.IsQuotientMap (mk (w := w) (a := a) (Q := Q) Γ) := isQuotientMap_quotient_mk'
  refine ⟨h.surjective, h.continuous, fun U hU => h.isOpen_preimage.mp ?_⟩
  apply isOpen_iff_mem_nhds.mpr
  rintro B ⟨D, hD, he⟩
  obtain ⟨f, hc, hf, hm⟩ := exists_move Γ hQ B D he.symm
  filter_upwards [(hc.tendsto B).eventually (hU.mem_nhds (hf.symm ▸ hD))] with T hT
  exact ⟨f T, hT, (hm T).symm⟩

include hQ hI in
theorem t2Space : T2Space (PolarizedQuotient w a Q Γ) :=
  (t2Space_iff_of_isOpenQuotientMap (isOpenQuotientMap Γ hQ)).mpr (isClosed_relation Γ hQ hI)

end PolarizedQuotient

/-- In particular the polarized quotient by actual monodromy
is Hausdorff. The reference fiber is arbitrary. -/
theorem Variation.t2Space_polarizedMonodromy {X : Type} [TopologicalSpace X] {n : ℕ}
    {M : ProjectiveModel X n} (V : Variation M r) (z : X) :
    T2Space (PolarizedQuotient V.weight V.label (V.Q z) (V.monodromyGroup z)) := by
  apply PolarizedQuotient.t2Space
  · rintro _ ⟨γ, rfl⟩
    exact V.transportChange_isometry γ
  · rintro _ ⟨γ, rfl⟩
    exact V.transportChange_integral γ

end ZilberPink.Coordinates
