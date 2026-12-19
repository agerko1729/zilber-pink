import ZilberPink.DeckSections
import ZilberPink.AAIPi
import ZilberPink.ZTBasis
import ZilberPink.LocalLattice
import ZilberPink.SPModelObj

/-!
# A variation from equivariant polarized horizontal flags

Coordinates on the path cover are read in the reference
fiber. A deck transformation acts on them by the inverse
of the corresponding transport matrix.
-/

namespace ZilberPink.Coordinates

open Set Filter PathCover Function Arithmetic
open scoped Topology
noncomputable section

variable (A : ModelObj) (z : A.X)

abbrev ModelObj.Universal := Total (A.M.point z)

structure DeckFiltration {r : ℕ} (w : ℤ) (a : Fin r → ℤ) (Q : Square ℚ r) where
  H : A.Universal z → Mat r
  polarized : ∀ x, Polarized w a Q (H x)
  horizontal : ∀ {d : ℕ} (f : Vec d → A.X) (g : Vec d → A.Universal z), A.M.Plot f →
    ContinuousAt g 0 → (∀ t, (g t).proj = A.M.point (f t)) →
    ∃ B, HorizontalFrame a (H ∘ g) B

namespace DeckFiltration

variable {A z} {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Square ℚ r} (D : DeckFiltration A z w a Q)

def Respects (g : A.M.Loops z) (T : Mat r) : Prop :=
  (∀ v u, pairing Q (T.mulVec v) (T.mulVec u) = pairing Q v u) ∧
  ∀ x p, T.mulVec '' piece a (D.H (deck g x)) p = piece a (D.H x) p

variable (ρ : A.M.Loops z →* Square ℤ r)

def IntegralAction := ∀ g, D.Respects g ((ρ g).map (Int.castRingHom ℂ))

variable (h : D.IntegralAction ρ) (S : DeckSections (A.M.point z))

def variation : Variation A.M r where
  weight := w
  label := a
  Q _ := Q
  patch i := A.M.point ⁻¹' S.U (A.M.point i)
  covers i := S.mem _
  openPatch i x hx := (A.M.eventually_point_iff x _).mp ((S.openU _).mem_nhds hx)
  change i j x := ρ (S.transition (A.M.point i) (A.M.point j) (A.M.point x))
  id_change _ _ _ := by rw [S.id,map_one]
  cocycle _ _ _ _ _ _ _ := by rw [← map_mul,S.cocycle]
  locallyConstant i j x hi hj :=
    ((A.M.eventually_point_iff x _).mp (S.near_transition (TraceBound.base_hasBasis A.smooth) hi hj)).mono
      fun _ he => congrArg ρ he
  H i x := D.H (S.s (A.M.point i) (A.M.point x))
  polarized _ _ _ := D.polarized _
  isometry _ _ _ _ _ := (h _).1
  compatibility i j x _ _ p := by
    have ht := (h (S.transition (A.M.point i) (A.M.point j) (A.M.point x))).2
      (S.s (A.M.point i) (A.M.point x)) p
    rwa [S.trans_spec] at ht
  transversality i _ f hf hi :=
    D.horizontal f (S.s (A.M.point i) ∘ A.M.point ∘ f) hf
      ((S.cont _ _ hi.self_of_nhds).comp_of_eq hf.continuousAt_point rfl) (fun _ => S.proj _ _)

theorem integerPi_eq : (D.variation ρ h S).integerPiMatrices z = ρ := by
  let V := D.variation ρ h S
  apply MonoidHom.ext
  intro a
  obtain ⟨γ,hγ⟩ := Path.Homotopic.Quotient.mk_surjective a.toPath
  let Γ := lift (PathCover.point (A.M.point z)) γ
  let k := fun t : unitInterval => S.label (γ t) (Γ t)
  let U := fun t : unitInterval => ρ (k t)⁻¹ * V.liftMatrix γ t
  have he (i : A.M.Points) (t : unitInterval) :
      ρ (k t)⁻¹ = ρ (S.label i (Γ t))⁻¹ * V.change (A.M.value i) (A.M.value (γ t)) (A.M.value (γ t)) := by
    have he : S.transition i (γ t) (γ t) * k t = S.label i (Γ t) := S.trans_label i (γ t) (Γ t)
    change ρ (k t)⁻¹ = ρ (S.label i (Γ t))⁻¹ * ρ (S.transition i (γ t) (γ t))
    rw [← map_mul,← he,mul_inv_rev,mul_assoc,inv_mul_cancel,mul_one]
  have hl : IsLocallyConstant U := by
    apply (IsLocallyConstant.iff_eventually_eq U).mpr
    intro t
    let i := γ t
    have h₁ := (Γ.continuous.tendsto t).eventually
      (S.near_label (TraceBound.base_hasBasis A.smooth) (i := i) (S.mem i))
    have h₂ := V.liftMatrix_near_in γ t (A.M.value i) (V.covers _)
    filter_upwards [h₁,h₂] with s h₁ h₂
    simp only [U,he i,mul_assoc,h₁,h₂.2]
  have h₀ : k 0 = 1 := by
    simp only [k,Path.source]
    rw [← deck_one (PathCover.point (A.M.point z)),S.pointed_label]
  have h₁ : k 1 = a := by
    simp only [k,Path.target]
    rw [loop_end,S.pointed_label]
    exact hγ
  have hh := hl.apply_eq_of_preconnectedSpace 1 0
  simp only [U,h₀,h₁,inv_one,map_one,Variation.liftMatrix_zero,mul_one] at hh
  have ht := congrArg (fun T => ρ a * T) hh
  dsimp only at ht
  rw [← mul_assoc,← map_mul,mul_inv_cancel,map_one,one_mul,mul_one,Variation.liftMatrix_one] at ht
  have ha : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) = a := hγ
  rw [← ha] at ht ⊢
  apply Matrix.map_injective (f := Int.castRingHom ℂ) Int.cast_injective
  dsimp only
  rw [Variation.integerPiMatrices_cast]
  exact congrArg (fun T : Square ℤ r => T.map (Int.castRingHom ℂ)) ht

end DeckFiltration
end
end ZilberPink.Coordinates
