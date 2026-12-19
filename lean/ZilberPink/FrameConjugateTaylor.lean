import ZilberPink.FrameTaylorScaled

namespace ZilberPink.FrameConjugate

open Set Function Filter
open scoped Topology
noncomputable section

open FrameTaylor
variable {σ : ℂ ≃+* ℂ} {n : ℕ} {f g u v : ℂ → ℂ}

/-- Coefficientwise conjugacy of two analytic Taylor polynomials. -/
structure Related (σ : ℂ ≃+* ℂ) (n : ℕ) (f g : ℂ → ℂ) : Prop where
  first : AnalyticAt ℂ f 0
  second : AnalyticAt ℂ g 0
  eq : ∀ j < n, scaled 1 g j = σ (scaled 1 f j)

namespace Related

theorem coeff (h : Related σ n f g) {j : ℕ} (hj : j < n) :
    OrbitDescent.Jet.coeff g j = σ (OrbitDescent.Jet.coeff f j) := by
  simpa [scaled] using h.eq j hj

theorem congr (h : Related σ n f g) (hf : f =ᶠ[𝓝 0] u) (hg : g =ᶠ[𝓝 0] v) :
    Related σ n u v :=
  ⟨h.first.congr hf,h.second.congr hg,fun j hj => by rw [← scaled_congr _ hg,← scaled_congr _ hf,h.eq j hj]⟩

theorem const (a : ℂ) : Related σ n (fun _ => a) (fun _ => σ a) :=
  ⟨analyticAt_const,analyticAt_const,fun j _ => by rw [scaled_const,scaled_const]; split <;> simp⟩

theorem id : Related σ n (fun z => z) (fun z => z) := by
  refine ⟨analyticAt_id,analyticAt_id,fun j _ => ?_⟩
  unfold scaled OrbitDescent.Jet.coeff
  change 1^j * (iteratedDeriv j _root_.id 0 / _) = σ (1^j * (iteratedDeriv j _root_.id 0 / _))
  rw [iteratedDeriv_id]
  by_cases he : j = 1 <;> simp [he]

theorem add (hf : Related σ n f g) (hu : Related σ n u v) :
    Related σ n (fun z => f z + u z) (fun z => g z + v z) :=
  ⟨hf.first.add hu.first,hf.second.add hu.second,fun j hj => by
    rw [scaled_add _ hf.second hu.second,scaled_add _ hf.first hu.first,hf.eq j hj,hu.eq j hj,map_add]⟩

theorem mul (hf : Related σ n f g) (hu : Related σ n u v) :
    Related σ n (fun z => f z * u z) (fun z => g z * v z) := by
  refine ⟨hf.first.mul hu.first,hf.second.mul hu.second,fun j hj => ?_⟩
  rw [scaled_mul _ hf.second hu.second,scaled_mul _ hf.first hu.first,map_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_range] at hi
  rw [map_mul,hf.eq i (by omega),hu.eq (j-i) (by omega)]

theorem sub (hf : Related σ n f g) (hu : Related σ n u v) :
    Related σ n (fun z => f z - u z) (fun z => g z - v z) := by
  simpa [sub_eq_add_neg] using hf.add ((const (-1)).mul hu)

theorem pow (hf : Related σ n f g) (d : ℕ) :
    Related σ n (fun z => f z ^ d) (fun z => g z ^ d) := by
  induction d with
  | zero => simpa using const (σ := σ) (n := n) 1
  | succ d ih => simpa only [pow_succ] using ih.mul hf

theorem mul_next (hf : Related σ (n+1) f g) (hu : Related σ n u v) (hz : f 0 = 0) :
    Related σ (n+1) (fun z => f z * u z) (fun z => g z * v z) := by
  refine ⟨hf.first.mul hu.first,hf.second.mul hu.second,fun j hj => ?_⟩
  rw [scaled_mul _ hf.second hu.second,scaled_mul _ hf.first hu.first,map_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_range] at hi
  rw [map_mul,hf.eq i (by omega)]
  by_cases he : i = 0
  · simp [he,hz]
  rw [hu.eq (j-i) (by omega)]

theorem square (hf : Related σ n f g) (hz : f 0 = 0) (hw : g 0 = 0) :
    Related σ (n+1) (fun z => f z*f z) (fun z => g z*g z) := by
  refine ⟨hf.first.mul hf.first,hf.second.mul hf.second,fun j hj => ?_⟩
  rw [scaled_mul _ hf.second hf.second,scaled_mul _ hf.first hf.first,map_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_range] at hi
  by_cases he : i = 0
  · simp [he,hz,hw]
  by_cases he' : i = j
  · simp [he',hz,hw]
  rw [map_mul,hf.eq i (by omega),hf.eq (j-i) (by omega)]

end Related
end
end ZilberPink.FrameConjugate
