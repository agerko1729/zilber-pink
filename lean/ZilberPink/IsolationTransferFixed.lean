import ZilberPink.IsolationTransferLift

/-!
# Coordinates shared with isolated data stay fixed in every nearby integral presentation
-/

namespace ZilberPink.Fuchsian

open Function Set Filter
open Coordinates
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

namespace Infinitesimal

open PlaneVariation LogDegree
variable {r : ℕ} {A B C F U : ℂ → Mat r} {e : ℕ} {p : ℂ}

namespace Equations

open Matrix
variable {K : Type} [CommRing K] (φ : K →+* ℂ) {d : Fin r → ℤ} {m : ℤ}

variable {l : ℕ}

open PathCover PlaneFlag
variable {P : Finset ℂ}

open FrameTuple FreeCoordinates
variable {h n q : ℕ} {p : Vec (h+r*r)} {C : Specialization.Chart p n}
    {w : Vec h → Space d l} {v : Vec h → Fin l → ℂ} {x : punctured P}

namespace Filtered

open ArithmeticKernel
local notation "k₀" => algebraicClosure ℚ ℂ
variable {a : Fin r → ℤ} {u : ℤ} {e : ℕ}

open BoundaryFamily RealizedFamily
variable {W : Slots d l → Ring h} {Q B : FamilyMatrix h r} {N : Mat r}
    {V : Variation (AffineLine.model P) r} {S : Set (Path x x)} {t : Vec n}

open GaugeFamily
namespace IsolationTransfer
variable {f : Fin r → ℤ} {i k m : ℕ} {D : Finset ℂ}

variable {Y : Slots f i → Ring m} {s : Fin l → Fin h} {u : Fin i → Fin m}
    {z : Vec (m+r*r)} {T : PolMat r}

theorem lift_integral
    (hp : Finset.univ.image (base h r p ∘ s) = P)
    (hd : scalarPart (basis W (base h r p)) = polePolynomial P)
    (hn : NormalSplit P (coeff W (base h r p)) d) (R : Realization V (coeff W (base h r p)))
    (he : ConjugateReturn.initial x R = FrameTuple.matrix h r p)
    (hz : BasedPresentation Y (fun b => b ∘ u) V x z) :
    ∃ J : Vec (m+r*r) → Vec (h+r*r), Tendsto J (𝓝 z) (𝓝 p) ∧
    ∀ᶠ t in 𝓝 z, Specialization.Specializes (base m r z) (base m r t) →
      IntegralAt Y (fun b => b ∘ u) x.val t →
      Specialization.Specializes (base h r p) (base h r (J t)) ∧ IntegralAt W (fun b => b ∘ s) x.val (J t) ∧
      (∀ i j, base h r p i = base m r z j → base h r (J t) i = base m r t j) ∧
      Finset.univ.image (base h r (J t) ∘ s) = Finset.univ.image (base m r t ∘ u) := by
  obtain ⟨U,hU⟩ := hz.realized
  obtain ⟨e,T,hT,hdet,hh⟩ := comparison R U hn.fitted.logarithmicEnds hz.normal.fitted.logarithmicEnds
    (central_clears _ hd) (central_clears _ hz.denominator) x
  rw [he,hU] at hh
  obtain ⟨K,G,hK,hk,hG,hg,ht⟩ := lift_equations x hp hz.poles hd hz.denominator hT
  let F := fun t => G (base m r t) x.val
  have hf : F z = overPoles P e T x.val := congrFun hg _
  have hN : (F z).det ≠ 0 := by rwa [hf]
  have hb := (analytic_base m r z).continuousAt
  have hF : ContinuousAt F z := hG.comp hb
  let B := fun t => (F t)⁻¹ * FrameTuple.matrix m r t
  have hc : ContinuousAt B z :=
    ((FormCorrection.inv_at hN).comp_of_eq hF rfl).mul
      (show Continuous (FrameTuple.matrix m r) from continuous_pi fun _ => continuous_pi fun _ => continuous_apply _).continuousAt
  let J := fun t => pack (K (base m r t)) (B t)
  have hJ : ContinuousAt J z := by
    apply continuousAt_pi.mpr
    intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [J,pack,Fin.append_left];exact continuousAt_pi.mp (hK.comp hb) j
    simp only [J,pack,Fin.append_right];exact continuousAt_pi.mp (continuousAt_pi.mp hc _) _
  have hj : J z = p := by
    simp only [J,hk,B,hf,← hh,nonsing_inv_mul_cancel_left _ _ (isUnit_iff_ne_zero.mpr hdet),pack_base_matrix]
  have hd' : ContinuousAt (fun t => base m r t ∘ u) z := continuousAt_pi.mpr fun j => continuousAt_pi.mp hb (u j)
  refine ⟨J,hj ▸ hJ.tendsto,?_⟩
  filter_upwards [hb.eventually ht,(continuous_id.matrix_det.continuousAt.comp hF).eventually_ne hN,
    hd'.eventually (distinct_near hz.distinct)] with t ht hdet hinj hs hI
  have hD : scalarPart (basis Y (base m r t)) = polePolynomial (Finset.univ.image (base m r t ∘ u)) := by
    exact ScottMotion.specializes_denominator_base (s:=u) (hz.denominator.trans (congrArg polePolynomial hz.poles.symm))
      hz.distinct hinj hs
  obtain ⟨ha,heq,hP,hG⟩ := ht hs hD
  have hI' : IntegralAt W (fun b => b ∘ s) x.val (J t) := by
    simp only [IntegralAt,J,base_pack,matrix_pack,punctures,hP]
    exact IntegralSystem.pull_horizontal hI hG hdet (mul_nonsing_inv_cancel_left _ _ (isUnit_iff_ne_zero.mpr hdet))
  have hk' : base h r (J t) = K (base m r t) := base_pack _ _
  rw [hk']
  exact ⟨ha,hI',heq,hP⟩

theorem fixed_near (hi : IsolatedData W (fun b => b ∘ s) x.val p)
    (hp : Finset.univ.image (base h r p ∘ s) = P)
    (hd : scalarPart (basis W (base h r p)) = polePolynomial P)
    (hn : NormalSplit P (coeff W (base h r p)) d) (R : Realization V (coeff W (base h r p)))
    (he : ConjugateReturn.initial x R = FrameTuple.matrix h r p)
    (hz : BasedPresentation Y (fun b => b ∘ u) V x z) :
    ∀ᶠ t in 𝓝 z, Specialization.Specializes (base m r z) (base m r t) →
      IntegralAt Y (fun b => b ∘ u) x.val t →
      (∀ i j, base h r p i = base m r z j → base m r t j = base m r z j) ∧
      Finset.univ.image (base m r t ∘ u) = P := by
  obtain ⟨J,hJ,hh⟩ := lift_integral hp hd hn R he hz
  filter_upwards [hh,hJ.eventually hi.2] with t hh hj hs hI
  obtain ⟨ha,hI',heq,hP⟩ := hh hs hI
  rw [hj ha hI'] at heq hP
  exact ⟨fun i j h => (heq i j h).symm.trans h,hP.symm.trans hp⟩

end IsolationTransfer

end Filtered

end Equations

end Infinitesimal
end
end ZilberPink.Fuchsian
