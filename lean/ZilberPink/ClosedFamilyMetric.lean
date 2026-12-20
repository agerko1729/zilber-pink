import ZilberPink.ClosedFamilyCompare
import ZilberPink.DeckPeriod
import ZilberPink.WeilEnergyFrame

/-! A fixed deck action controls all reference metrics through the
Weil operator of a single polarized splitting. -/

namespace ZilberPink.Coordinates.ClosedFamily

open Set Filter Function Matrix PuncturedLine DiskMetric
open scoped Topology Matrix.Norms.Elementwise
noncomputable section

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}

open PathCover Arithmetic

variable {A : ModelObj} {z : A.X} {α : Type} {l : Filter α} {H : α → A.Universal z → Mat r}
    {c : A.Universal z → ℂ} {ρ : A.M.Loops z →* Square ℤ r} {B : Mat r}

def imageMatrix (ρ : A.M.Loops z →* Square ℤ r) (g : A.M.Loops z) := (ρ g).map (Int.castRingHom ℂ)

def Equivariant (Q : Square ℚ r) (ρ : A.M.Loops z →* Square ℤ r) (F : A.Universal z → Mat r) : Prop :=
  ∀ g, ∃ e : RationalChange r, e.l = imageMatrix ρ g ∧ e.integral ∧
    (∀ v u, pairing Q (e.l.mulVec v) (e.l.mulVec u) = pairing Q v u) ∧ ∀ q, e.l * F (deck g q) = F q

theorem equivariant_weilFrame (V : Variation A.M r) (z : A.X) :
    Equivariant (V.Q z) (V.integerPiMatrices z) V.weilFrame := by
  intro g
  obtain ⟨γ,hγ⟩ := Path.Homotopic.Quotient.mk_surjective g.toPath
  change FundamentalGroup.fromPath (.mk γ) = g at hγ
  subst g
  refine ⟨V.transportChange γ,?_,V.transportChange_integral γ,V.transportChange_isometry γ,?_⟩
  · rw [imageMatrix,Variation.integerPiMatrices_cast]
    rfl
  intro q
  let g := FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)
  have he : V.transportChange γ * V.backChange (deck g q) = V.backChange q := by
    change V.transportChange γ * (V.arcChange _ ((Path.Homotopic.Quotient.mk γ).trans q.path))⁻¹ = _
    rw [V.arcChange_trans,V.arcChange_mk,_root_.mul_inv_rev]
    have he : γ.map (Homeomorph.refl A.M.Points).continuous = γ := by ext; rfl
    rw [he]
    exact mul_inv_cancel_left (V.transportChange γ) (V.backChange q)
  change (V.transportChange γ).l * ((V.backChange (deck g q)).l * V.H _ _) = _
  rw [←mul_assoc,←RationalChange.mul_l,he]
  rfl

theorem bounded_deck (hc : Continuous c) (hh : ∀ q, HasDisk c l w a Q H q)
    (he : ∀ᶠ i in l, Equivariant Q ρ (H i)) (hB : Polarized w a Q B)
    (hspan : torusOperator w a B Complex.I ∈ Submodule.span ℂ (Set.range (imageMatrix ρ))) (q : A.Universal z) :
    Bounded l w a Q (fun i => H i q) := by
  have hp := (hh q).polarized
  have hb : Bound l w a Q (fun i => H i q) (torusOperator w a B Complex.I) := by
    apply bound_span hp _ hspan
    rintro _ ⟨g,rfl⟩
    obtain ⟨C,hC,h⟩ := compare_global hc hh (deck g q) q
    refine ⟨C,hC,?_⟩
    filter_upwards [h,he,hp,(hh (deck g q)).polarized] with i hi he hp hp' v hv
    obtain ⟨e,he,hI,hQ,hg⟩ := he g
    have hm : e ∈ integralFlagTransports a Q Q (H i (deck g q)) (H i q) := by
      refine ⟨hI,hQ,fun p => ?_⟩
      unfold step
      rw [← columnSpace_mul,hg]
    rw [←he]
    exact (quadratic_weilForm_transport hp' hp hm v).le.trans (hi v hv)
  obtain ⟨D,_,hD⟩ := compare_center hB hp hb
  exact bounded_of_comparison hD

end
end ZilberPink.Coordinates.ClosedFamily
