import ZilberPink.BoundaryFamilyLocal
import ZilberPink.BoundaryFamilyMoving

/-! Uniform positivity on the entire moving line. The rank tests
may be imposed independently at each end. -/

namespace ZilberPink.Fuchsian.BoundaryFamily

open Matrix Filter Set Coordinates PlaneVariation PathCover
open scoped Topology
noncomputable section

variable {r : ℕ} {P : Finset ℂ} {V : Variation (AffineLine.model P) r}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {H : Data E r} {s : E} {F : E × ℂ → Mat r} {x : punctured P}
  {R : Realization V (H.coeff s)} {U : Motion H s P}

structure TestedEnds (R : Realization V (H.coeff s)) (U : Motion H s P) (F : E × ℂ → Mat r) where
  J : (p : Pole P) → V.EndBasis (line P) p
  T : Pole P → ℂ × E → Mat r
  link : ∀ p, H.Link s (U.chart p) (T p)
  test : (p : Pole P) → EndTest (J p) R (U.chart p) (T p) F

def TestedEnds.Ranks (D : TestedEnds R U F) (y : E) := ∀ p, (D.test p).Ranks y

def Data.Basis (H : Data E r) (F : E × ℂ → Mat r) (y : E) := ∀ z ∈ H.D y, (F (y,z)).det ≠ 0

omit [NormedAddCommGroup E] [NormedSpace ℂ E] in
theorem Center.pathConnected (h : Center H s F x R) : PathConnectedSpace (H.D s) := by
  rw [h.domain]
  exact pathConnected_punctured P

theorem TestedEnds.global_polar (D : TestedEnds R U F) (h : Center H s F x R) (hr : H.Regular s)
    (hF : ∀ z ∈ H.D s, ContinuousAt F (s,z)) (hb : H.Basis F s) :
    ∀ᶠ y in 𝓝 s, H.Admissible V.weight V.label (form V x) F y → H.Basis F y → D.Ranks y →
      ∀ z, H.Polar V.weight V.label (form V x) F y z := by
  haveI := h.pathConnected
  let B := fun y z => H.Admissible V.weight V.label (form V x) F y → H.Basis F y → D.Ranks y →
    H.Polar V.weight V.label (form V x) F y z
  have ht : ∀ᶠ y in 𝓝 s, ∀ z ∈ H.D y, B y z := by
    apply U.global
    · intro z hz
      have hx : z ∈ H.D s := by rw [h.domain];exact hz
      obtain ⟨M,hM⟩ := hr.exists_reached hx
      have hp := central_polar h.flags hz (hb z hx) (h.reached hM)
      exact (hr.interior (hF z hx) hM hp).mono fun _ hp _ hA _ _ => hp hA
    intro p
    filter_upwards [(D.test p).local_polar h hr (U.center p) (D.link p)] with t hp hn hd ha hb hR
    exact hp hn (hR p) ha (hb _ hd)
  filter_upwards [ht] with y hy ha hb hR z M hM
  exact hy z hM.choose_spec.choose ha hb hR _ hM

end
end ZilberPink.Fuchsian.BoundaryFamily
