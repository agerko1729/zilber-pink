import ZilberPink.MotionSpectrumModel
import ZilberPink.MotionSpectrumAnalytic

/-!
# Globalizing a local spectrum along the smooth arithmetic model
-/

namespace ZilberPink.ScottMotion

open Set Function Filter Matrix Coordinates PathCover Fuchsian Fuchsian.Infinitesimal
open Equations Equations.Filtered PlaneVariation ConjugateReturn AffineLine
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {r l n : ℕ} {P D : Finset ℂ} {x : punctured P} {y : punctured D} {w : ℂ}
    {A : ℂ → Mat r} {L : Mat r} {S : Set (Path x x)}

open Equations.Filtered.Exceptional
namespace SpectrumModel
variable {p : Vec n} {π : Fin l → Fin n} (M : SpectrumModel p π w) {B : Vec n → ℂ → Mat r}

def sites (t : M.T.M.Points) := Finset.univ.image (M.tuple t ∘ π)

theorem ordinary (t : M.T.M.Points) : w ∉ M.sites t := by
  rintro ht
  obtain ⟨i,_,he⟩ := Finset.mem_image.mp ht
  exact (M.good _).2 i he

def values (B : Vec n → ℂ → Mat r) (t : M.T.M.Points) := spectrumAt (M.sites t) w (B (M.tuple t))

theorem propagate {K : Set ℂ} (hK : K.Countable)
    (hB : ∀ t z, z ∉ M.sites t → AnalyticAt ℂ (uncurry B) (M.tuple t,z))
    (he : ∀ᶠ t in 𝓝 (M.T.M.point M.b), M.values B t = K) (z : M.T.M.Points) : M.values B z = K := by
  let T := {t | M.values B t = K}
  have hc : IsClosed (interior T) := by
    apply isClosed_of_closure_subset
    intro x hx
    obtain ⟨E,_,_,hE⟩ := Configuration.model_patch M.hT M.T.smooth.2 M.hj (s:=M.i ∘ π)
      (P:=M.sites) (fun _ => rfl) (M.T.M.value x)
    let v := M.tuple ∘ E.f
    let u := fun t => v t ∘ π
    have hv : AnalyticAt ℂ v E.b := by
      have hh : v = fun t => E.D.g t ∘ M.i := funext fun t => congrArg (· ∘ M.i) (hE t).symm
      rw [hh];exact analyticAt_pi_iff.mpr fun i => analyticAt_pi_iff.mp (E.D.analytic _ E.member) _
    let y : punctured (M.sites (E.f E.b)) := ⟨w,M.ordinary _⟩
    obtain ⟨S,hS,hg⟩ := exists_generating_loops _ y
    have hu : ContinuousAt u E.b := continuousAt_pi.mpr fun i => continuousAt_pi.mp hv.continuousAt (π i)
    have ha (t) : AnalyticOnNhd ℂ (B (v t)) (punctured (Finset.univ.image (u t))) :=
      fun z hz => (hB (E.f t) z hz).comp_of_eq (analyticAt_const.prod analyticAt_id) rfl
    have hh := analytic_spectrum (B:=B ∘ v) hu (M.good _).1 rfl hS hg (by
      intro a ha
      exact (hB _ a ha).comp_of_eq ((hv.comp_of_eq analyticAt_fst rfl).prod analyticAt_snd) rfl)
      (Eventually.of_forall ha)
    apply spectrum_from_interior (b:=fun i t => wordTrace S (B (v t)) 1 i) hK hx E.near
    filter_upwards [hh,E.D.openU.mem_nhds E.member] with t ht he
    exact ⟨E.continuous _ he,ht⟩
  letI := M.T.M.preconnectedSpace_points_iff.mpr M.T.M.classicallyConnected
  have h : interior T = univ := (show IsClopen (interior T) from ⟨hc,isOpen_interior⟩).eq_univ
    ⟨_,mem_interior_iff_mem_nhds.mpr he⟩
  exact interior_subset (s:=T) (show z ∈ interior T by rw [h];exact mem_univ _)

end SpectrumModel

end
end ZilberPink.ScottMotion
