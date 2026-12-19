import ZilberPink.ADEGrowth

/-! # Matrix operations on estimates relative to one height -/

namespace ZilberPink.Coordinates.SplitLimit.GradedEnd

open Filter HodgeMinors Matrix
open scoped Topology Matrix.Norms.Elementwise

variable {α : Type} {r : ℕ} {l : Filter α} {x y : α → ℝ} {f g : α → Mat r}

def ModerateM (l : Filter α) (x : α → ℝ) (f : α → Mat r) : Prop := ∀ i j, Moderate l x (fun b => f b i j)

def RapidM (l : Filter α) (x : α → ℝ) (f : α → Mat r) : Prop := ∀ i j, Rapid l x (fun b => f b i j)

theorem ModerateM.const (hx : Tendsto x l atTop) (M : Mat r) : ModerateM l x (fun _ => M) :=
  fun _ _ => Moderate.const hx _

theorem ModerateM.of_tendsto (hx : Tendsto x l atTop) {M : Mat r} (hf : Tendsto f l (𝓝 M)) : ModerateM l x f :=
  fun i j => Moderate.of_tendsto hx (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hf i) j)

theorem ModerateM.mul (hx : Tendsto x l atTop) (hf : ModerateM l x f) (hg : ModerateM l x g) :
    ModerateM l x (fun b => f b * g b) :=
  fun i j => Moderate.sum hx Finset.univ fun k => (hf i k).mul (hg k j)

theorem ModerateM.transfer (hf : ModerateM l x f) (hx : Tendsto x l atTop) {c : ℝ}
    (h : Tendsto (fun b => x b / y b) l (𝓝 c)) : ModerateM l y f :=
  fun i j => (hf i j).transfer hx h

theorem ModerateM.phase (hx : Tendsto x l atTop) {N : Mat r} (hn : IsNilpotent N) {z : α → ℂ}
    (hz : Moderate l x z) : ModerateM l x (fun b => HodgeMinors.phase N (z b)) := by
  intro i j
  obtain ⟨p,hp⟩ := LogPolynomial.Frame.exp_nilpotent hn i j
  have he (t : ℂ) : HodgeMinors.phase N t i j =
      ∑ k ∈ Finset.range (p.natDegree+1), (p.coeff k).val 0 * t^k := by
    change NormedSpace.exp (t • N) i j = _
    rw [show NormedSpace.exp (t • N) i j = LogPolynomial.evaluate 0 t p from (hp 0 t).symm]
    exact Polynomial.eval₂_eq_sum_range ..
  simp_rw [he]
  exact Moderate.sum hx _ fun k => (Moderate.const hx _).mul (hz.pow hx k)

theorem RapidM.zero (hf : RapidM l x f) : Tendsto f l (𝓝 0) :=
  tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => (hf i j).zero

theorem RapidM.mul (hx : Tendsto x l atTop) (hf : RapidM l x f) (hg : ModerateM l x g) :
    RapidM l x (fun b => f b * g b) :=
  fun i j => Rapid.sum Finset.univ fun k => (hf i k).mul hx (hg k j)

theorem RapidM.left (hx : Tendsto x l atTop) (hf : RapidM l x f) (hg : ModerateM l x g) :
    RapidM l x (fun b => g b * f b) := by
  intro i j
  simp only [Matrix.mul_apply]
  exact Rapid.sum _ fun k => by simpa only [mul_comm] using (hf k j).mul hx (hg i k)

theorem RapidM.add (hf : RapidM l x f) (hg : RapidM l x g) :
    RapidM l x (fun b => f b + g b) := fun i j k => by
  simpa only [Matrix.add_apply,mul_add,zero_add] using (hf i j k).add (hg i j k)

theorem RapidM.analytic {t : α → ℂ} (ht : Tendsto t l (𝓝[≠] 0)) {F : ℂ → Mat r} (hF : AnalyticAt ℂ F 0) :
    RapidM l (fun b => GradedEnd.y (t b)) (fun b => F (t b) - F 0) := by
  exact fun i j => Rapid.analytic ht (analyticAt_pi_iff.mp (analyticAt_pi_iff.mp hF i) j)

theorem RapidM.perturb (hx : Tendsto x l atTop) {L T R : α → Mat r} (ht : ModerateM l x T)
    (hr : ModerateM l x R) (hd : RapidM l x (fun b => L b - 1)) (hd' : RapidM l x (fun b => R b - 1)) :
    RapidM l x (fun b => L b * T b * R b - T b) := by
  have h := ((hd.mul hx ht).mul hx hr).add (hd'.left hx ht)
  have he (b : α) : (L b - 1) * T b * R b + T b * (R b - 1) = L b * T b * R b - T b := by noncomm_ring
  simpa only [he] using h

end ZilberPink.Coordinates.SplitLimit.GradedEnd
