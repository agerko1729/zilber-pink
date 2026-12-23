import ZilberPink.BelyiModel
import ZilberPink.LegendreDilation
import ZilberPink.BelyiExceptions
import ZilberPink.PeriodOrderRepresentation
import ZilberPink.TransvectionExamples

/-!
# A three-point system with an exceptional fiber
-/

/-!
## The cubic covering of the slope-one-half Legendre base
-/

namespace ZilberPink.Legendre.Dilation

open Coordinates.AffineLine Polynomial Set
noncomputable section

def cubic : Polynomial ℚ := C 3 * X^2 - C 2 * X^3

@[simp] theorem cubic_value (z : ℂ) : Belyi.value cubic z = 3*z^2 - 2*z^3 := by
  simp [Belyi.value,cubic]

theorem cubic_deriv (z : ℂ) : Belyi.value cubic.derivative z = 6*z*(1-z) := by
  simp [Belyi.value,cubic,derivative_pow]
  ring

theorem cubic_degree : cubic.natDegree = 3 := by
  unfold cubic
  compute_degree!

theorem cubic_poles (z : ℂ) :
    z ∈ poles (1/2) ↔ Belyi.value cubic z ∈ ({0,1} : Finset ℂ) := by
  have h₀ : Belyi.value cubic z = z*z*(-2*(z-3/2)) := by rw [cubic_value]; ring
  have h₁ : Belyi.value cubic z - 1 = (z-1)*(z-1)*(-2*(z-(-1/2))) := by rw [cubic_value]; ring
  have hl : lower (1/2) = -1/2 := by norm_num [lower]
  have hu : upper (1/2) = 3/2 := by norm_num [upper]
  simp only [poles,Finset.mem_insert,Finset.mem_singleton,hl,hu]
  rw [← sub_eq_zero (a := Belyi.value cubic z) (b := 1),h₁,h₀]
  simp only [mul_eq_zero,sub_eq_zero,show (-2:ℂ) ≠ 0 by norm_num,false_or,or_self]
  tauto

def cubicCover : PolynomialCover (poles (1/2)) {0,1} where
  poly := cubic
  punctures := Set.ext cubic_poles
  pass := by
    refine ⟨by rw [cubic_degree]; decide,?_⟩
    rintro _ ⟨z,(hz | hz),rfl⟩
    · exact (cubic_poles z).mp hz
    change Belyi.value cubic.derivative z = 0 at hz
    rw [cubic_deriv] at hz
    rcases mul_eq_zero.mp hz with hz | hz
    · exact (cubic_poles z).mp (by rw [(mul_eq_zero.mp hz).resolve_left (by norm_num)]; simp [poles])
    · exact (cubic_poles z).mp (by rw [(sub_eq_zero.mp hz).symm]; simp [poles])

theorem cubic_center (h : (1/2 : ℂ) ≠ 0) : coord (cubicCover.f (center h)) = 1/2 := by
  change Belyi.value cubic (1/2) = 1/2
  norm_num

end
end ZilberPink.Legendre.Dilation

/-!
## An exceptional fiber after induction on a finite cover
-/

namespace ZilberPink.Coordinates

open Function Set
noncomputable section

namespace ProjectiveModel.RegularInCharts

variable {A B : ModelObj} {f : A.X → B.X} (hf : A.M.RegularInCharts B.M f)

theorem exists_exceptional_push (ho : Surjective f) (hh : ∀ x, (f ⁻¹' {x}).Finite)
    (hc : IsCoveringMap hf.onPoints) {r : ℕ} (V : Variation A.M r) :
    ∃ W : WeightedVariation B.M 0, V.data.p (whole A.X) ≤ W.V.data.p (whole B.X) ∧
      MapsTo f V.exceptionalPoints W.V.exceptionalPoints := by
  obtain ⟨y⟩ := (inferInstance : Nonempty B.X)
  obtain ⟨q,⟨C⟩⟩ := hf.exists_directImageCharts hc (B.M.point y) (hh y)
  let W := C.push V.endomorphisms
  have h := (C.quotient V.endomorphisms).representation
  have he := hf.imageClosure_whole ho.denseRange
  refine ⟨⟨_,W,rfl⟩,?_,fun x hx => ?_⟩
  · have ht := h.period_le A.smooth (whole A.X)
    rw [V.endomorphisms_period,W.pullback_period hf B.smooth,he] at ht
    exact ht
  letI := A.M.t1
  letI := B.M.t1
  have hp : hf.imageClosure (ZilberPink.point x) = ZilberPink.point (f x) := by
    apply SetLike.coe_injective
    change closure (f '' {x}) = {f x}
    simp
  have ht := h.increment A.smooth (le_whole (ZilberPink.point x))
  rw [V.endomorphisms_orbit,V.endomorphisms_orbit,(W.pullback_ranks hf B.smooth _).2,
    (W.pullback_ranks hf B.smooth _).2,hp,he,W.domain_point,V.domain_point] at ht
  change V.pointOrbitRank x + 2 ≤ V.data.a (whole A.X) at hx
  change W.pointOrbitRank (f x) + 2 ≤ W.data.a (whole B.X)
  omega

end ProjectiveModel.RegularInCharts
end
end ZilberPink.Coordinates

/-! ## The three-point example -/

namespace ZilberPink.Legendre.Dilation

open Coordinates Set AffineLine
noncomputable section
local notation "L" => ThreePointOptima.base {0,1}

/-- The center survives the cubic covering. Its orbit dimension drops
by at least two in the induced weight-zero variation. -/
theorem three_point_witness :
    ∃ W : WeightedVariation (L).M 0, 4 ≤ W.r ∧ W.V.data.p (whole (L).X) = 1 ∧
      2 ≤ W.V.data.a (whole (L).X) ∧ (∀ z, 4 ≤ W.V.monodromyDimension z) ∧
      ∃ x ∈ W.V.exceptionalPoints, coord x = 1/2 := by
  have h : (1/2:ℂ) ≠ 0 := by norm_num
  have hp : (1/2:ℂ) ≠ 1 := by norm_num
  have hm : (1/2:ℂ) ≠ -1 := by norm_num
  let C := cubicCover
  let x := C.f (center h)
  obtain ⟨_,ht,hr⟩ := independent_ranks h hp hm (center h)
  obtain ⟨W,hw,he⟩ := ProjectiveModel.RegularInCharts.exists_exceptional_push
    (A := ThreePointOptima.base (poles (1/2))) (B := L) C.regular C.onto C.finite C.cover (system h)
  have hx : W.V.pointOrbitRank x + 2 ≤ W.V.data.a (whole (L).X) :=
    he (show (system h).pointOrbitRank (center h) + 2 ≤ (system h).data.a (whole _) by rw [center_rank,hr]; norm_num)
  have hd : 0 ≤ W.V.pointOrbitRank x := Filtered.rank_nonneg _ _
  have ha : 2 ≤ W.V.data.a (whole (L).X) := by omega
  have hv : W.V.data.p (whole (L).X) = 1 :=
    le_antisymm ((W.V.period_le_sdim _).trans (sdim_whole _).le) (ht.symm.trans_le hw)
  refine ⟨W,?_,hv,ha,?_,x,hx,cubic_center h⟩
  · by_contra! hn
    have hu := W.V.domain_le_one_low_rank (by omega) (whole (L).X)
    omega
  intro z
  by_contra! hn
  have hs := W.V.spread_of_small_monodromy (L).smooth z (by omega)
  have hu := (W.V.orbitSpreadLE_iff (whole (L).X)).mp hs x (mem_univ _)
  omega

end
end ZilberPink.Legendre.Dilation
