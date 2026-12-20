import ZilberPink.HodgePatchesLevel
import ZilberPink.HodgeExceptionRecenter
import ZilberPink.GaugeFamilyFull

/-!
# Reparametrizing the images of all nearby integral presentations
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

variable [Fintype S] (H : HodgeChart C W Q B v e V x N S)

include H in
theorem HodgeChart.integral_center : IntegralAt W v x.val (unmark N p) :=
  (H.returnsIntegral_iff (C.center.trans (remark_unmark p H.mark).symm)).mp (H.integral_level.self_of_nhds H.level)

include H in
/-- Ignore any change in the presentation of the horizontal form.
Every sufficiently close integral presentation of the same arithmetic
type is represented on the specified joint level. -/
theorem HodgeChart.integral_recover (hx : IsAlgebraic ℚ x.val) :
    ∃ J : Vec (h+r*r) → Vec n, Tendsto J (𝓝 (unmark N p)) (𝓝 0) ∧
      ∀ᶠ y in 𝓝 (unmark N p), Specialization.Specializes (unmark N p) y → IntegralAt W v x.val y →
        BettiLevel S C W Q e V N (J y) ∧ source C (J y) = base h r y := by
  obtain ⟨L,hL,hl⟩ := unmark_recover C H.marking H.mark
  obtain ⟨K,hK,hc⟩ := (H.correct hx).self_of_nhds H.level
  refine ⟨K ∘ L,hK.comp hL,?_⟩
  filter_upwards [hl,hL.eventually H.return_level,hL.eventually hc] with y hl hr hc hy hi
  obtain ⟨hg,he⟩ := hl hy
  obtain ⟨hd,hb⟩ := hc (hr ((H.returnsIntegral_iff hg).mpr hi))
  exact ⟨hd,hb.trans he⟩

variable {f : Vec h → Vec q}

def HodgeChart.patch (H : HodgeChart C W Q B v e V x N S) (f : Vec h → Vec q) {k : ℕ}
    (s : Fin k → Fin q) (b : Vec k → Vec n) :=
  let F := f ∘ source C
  let w := select s (F 0)
  k = H.rank f ∧ AnalyticAt ℂ b w ∧ b w = 0 ∧
    (∀ᶠ z in 𝓝 w, BettiLevel S C W Q e V N (b z) ∧ select s (F (b z)) = z) ∧
    ∀ᶠ t in 𝓝 0, BettiLevel S C W Q e V N t → F (b (select s (F t))) = F t

theorem HodgeChart.exists_patch (hf : ∀ i, RegularOverAlgebraics C.g (fun t => f (source C t) i)) :
    ∃ (k : ℕ) (s : Fin k → Fin q) (b : Vec k → Vec n), H.patch f s b := by
  obtain ⟨k,s,L,_,h⟩ := (H.separation.1 _ (f ∘ source C) hf).1
  obtain ⟨hr,_,_,b,hb,he,hu,hv⟩ := h.self_of_nhds
  exact ⟨k,s,b,hr.symm,hb,he,hu.mono (fun _ h => ⟨(H.level.eq_iff _).mp h.1,h.2⟩),
    hv.mono fun _ h hi => h ((H.level.eq_iff _).mpr hi)⟩

end Filtered

end Equations

end Infinitesimal
end
end ZilberPink.Fuchsian
