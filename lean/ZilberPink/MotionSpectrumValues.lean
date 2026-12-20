import ZilberPink.MotionSpectrumOrbit
import ZilberPink.MotionRealizationValues

/-!
# Preservation of the unmarked trace spectrum under arithmetic conjugation
-/

namespace ZilberPink.ScottMotion

open Set Function Filter Matrix Coordinates PathCover Fuchsian Fuchsian.Infinitesimal
open Equations Equations.Filtered PlaneVariation ConjugateReturn AffineLine
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {r l n : ℕ} {P D : Finset ℂ} {x : punctured P} {y : punctured D} {w : ℂ}
    {A : ℂ → Mat r} {L : Mat r} {S : Set (Path x x)}

open ArithmeticKernel FrameTuple GaugeFamily
variable {d : Fin r → ℤ} {h : ℕ} {p q : Vec (h+r*r)} {W : Slots d l → Ring h}
    {s : Fin l → Fin h} {V : Variation (model P) r}

open Energy.Characters LogDegree

def bettiSpectrum (V : Variation (model P) r) (x : punctured P) :=
  range fun g => (V.loopMatrices (classicalLine P) x g).trace

theorem bettiSpectrum_integral (V : Variation (model P) r) (x : punctured P) :
    bettiSpectrum V x ⊆ range (fun s : ℤ => (s:ℂ)) := by
  rintro _ ⟨g,rfl⟩
  obtain ⟨B,hB⟩ := V.loopMatrices_integral (classicalLine P) x g
  refine ⟨B.trace,?_⟩
  dsimp only
  rw [← hB,← AddMonoidHom.map_trace]
  rfl

theorem bettiSpectrum_eq (R : Realization V A) :
    bettiSpectrum V x = spectrumAt P x.val A := by
  have ha : AnalyticOnNhd ℂ A (punctured P) := fun _ hz => R.analytic_connection hz
  rw [spectrumAt_eq_range x ha (initial_det x R)]
  simp only [betti R ha,bettiSpectrum]

def PreservesSpectrum (V : Variation (model P) r) (x : punctured P) : Prop :=
  ∀ (A : ℂ → Mat r) (d : Fin r → ℤ) (R : Realization V A) (hn : NormalSplit P A d)
    (σ : ArithmeticAut) (y : punctured (P.image σ)) (e : Change ⟨P,x⟩ ⟨P.image σ,y⟩), σ x.val = y.val →
    range (fun g => (moved R hn σ e g).trace) = bettiSpectrum V x

theorem moved_spectrum (R : Realization V A) (hn : NormalSplit P A d)
    (σ : ArithmeticAut) {y : punctured (P.image σ)} (e : Change ⟨P,x⟩ ⟨P.image σ,y⟩) :
    range (fun g => (moved R hn σ e g).trace) = spectrumAt (P.image σ) y.val (conjugate σ A) := by
  rw [spectrumAt_eq_range y (analytic_image hn σ) (initial_map_det x R σ)]
  apply Subset.antisymm
  · rintro _ ⟨g,rfl⟩
    exact ⟨e.loops g,rfl⟩
  rintro _ ⟨g,rfl⟩
  obtain ⟨t,rfl⟩ := e.loops.surjective g
  exact ⟨t,rfl⟩

theorem exists_spectrum_presentation (hx : IsAlgebraic ℚ x.val) (hm : MotionAligns V x) :
    ∃ (A : ℂ → Mat r) (d : Fin r → ℤ) (_ : Realization V A), NormalSplit P A d ∧
      ∀ σ : ArithmeticAut, spectrumAt (P.image σ) x.val (conjugate σ A) = bettiSpectrum V x := by
  obtain ⟨d,Y,Z,T,e,b,L,N,n,C,S,hS,H⟩ := exists_hodge_chart V x hx (0 : Vec 0)
  letI := hS
  let s := fun i : Fin P.card => Fintype.equivFin (Packet d P.card (count r b 0)) (.inr (.inl i))
  have hp := H.based
  obtain ⟨R,_⟩ := hp.realized
  refine ⟨_,d,R,hp.normal,fun σ => ?_⟩
  rw [bettiSpectrum_eq (x:=x) R]
  exact spectrum_orbit (s:=s) hp hm hx σ

theorem preservesSpectrum_of_motion (hx : IsAlgebraic ℚ x.val) (hm : MotionAligns V x) :
    PreservesSpectrum V x := by
  obtain ⟨_,_,R,hR,he⟩ := exists_spectrum_presentation hx hm
  intro A d D hn σ y E hy
  rw [moved_eq D hn hR σ E hy R,moved_spectrum,← hy,σ.fix hx,he]

end
end ZilberPink.ScottMotion
