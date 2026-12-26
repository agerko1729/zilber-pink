import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Join
import ZilberPink.Spectrum.Gathering.Tangents

/-!
# Convex hulls in the gathering argument

The spectral width is monotone under inclusion of convex hulls.
When a single pole moves away from a point in the hull, the old
pole stays in the new hull. This allows the cost of gathering an
index to be bounded by changing just one coordinate.
-/

namespace ZilberPink.Spectrum.SpectralFamily
open Tensor
noncomputable section
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Nontrivial ι]
    [Fintype κ] [DecidableEq κ] [Nontrivial κ]
    {K : Type*} [Field K] [NumberField K] {m : OrderKind} {W : Config ℂ → ℝ}
    (F : SpectralFamily K m W) (hw : ∀ C, 0 ≤ W C) (hd : ∀ x y, W (Config.pair x y) = dist x y)
include F hw

theorem width_le_of_range (p : ι → ℂ) (q : κ → ℂ) (hp : ∀ i, p i ∈ Set.range q) :
    W (Config.of p) ≤ W (Config.of q) := by
  choose f hf using hp
  let C := Config.of q
  have hm : MonotoneMap (· ≤ ·) (F.eval C) := fun _ _ h => F.mono C _ _ (m.of_le h)
  have he := F.compatible (Config.of p) C f (funext fun i => (hf i).symm) (↑(2:ℕ))
  rw [map_natCast, place_nat _ _ hm (by decide : 0 < 2), Nat.cast_ofNat, ← mul_assoc] at he
  have h := width_mono _ hm (Finset.subset_univ (Finset.univ.image f))
  rw [width_univ _ hm] at h
  rw [mul_right_cancel₀ (Real.log_pos (by norm_num)).ne' he]
  exact mul_le_of_le_one_right (hw C) h

include hd in
theorem width_le_of_hull (p : ι → ℂ) (q : κ → ℂ) (hp : ∀ i, p i ∈ convexHull ℝ (Set.range q)) :
    W (Config.of p) ≤ W (Config.of q) := by
  let S := {u : ι → ℂ | W (Config.of u) ≤ W (Config.of q)}
  have hc : Convex ℝ S := by
    intro x hx y hy a b ha hb hab
    have h := F.convex hw hd b hb (by linarith) 2 x y
    simp only [prices, map_ofNat, show 1-b = a by linarith, ← mul_assoc, ← add_mul] at h
    refine (le_of_mul_le_mul_right h (Real.log_pos (by norm_num))).trans ?_
    exact (add_le_add (mul_le_mul_of_nonneg_left hx ha)
      (mul_le_mul_of_nonneg_left hy hb)).trans_eq (by rw [← add_mul, hab, one_mul])
  have h : p ∈ convexHull ℝ (Set.univ.pi fun _ : ι => Set.range q) :=
    mem_convexHull_pi (fun i _ => hp i)
  refine convexHull_min ?_ hc h
  exact fun u hu => F.width_le_of_range hw u q (fun i => hu i (Set.mem_univ i))

end
end ZilberPink.Spectrum.SpectralFamily

namespace ZilberPink.Spectrum.Gather
open Set
variable {ι κ : Type*}

theorem move_pole [DecidableEq ι] (V : ι → ℂ) (i : ι) {t R : ℝ} {y z : ℂ} (ht : 0 < t) (hR : 0 < R)
    (hy : R⁻¹ • (y-z) ∈ convexHull ℝ (range V)) (j : ι) :
    t • V j ∈ convexHull ℝ (range (Function.update (fun k => t • V k) i ((t+R) • V i + z - y))) := by
  let q := Function.update (fun k => t • V k) i ((t+R) • V i + z - y)
  let S := convexHull ℝ (range q)
  have hs : Convex ℝ S := convex_convexHull _ _
  have hq k : q k ∈ S := subset_convexHull _ _ (mem_range_self k)
  have hstay k (hk : k ≠ i) : t • V k ∈ S := by simpa [q,hk] using hq k
  by_cases hj : j = i
  swap
  · exact hstay j hj
  subst j
  let A := {x : ℂ | t • x ∈ S}
  have hA : Convex ℝ A := by
    intro u hu v hv a b ha hb hab
    change t • (a • u + b • v) ∈ S
    rw [show t • (a • u + b • v) = a • (t • u) + b • (t • v) by module]
    exact hs hu hv ha hb hab
  have hn : A.Nonempty := ⟨t⁻¹ • q i, by simpa [A, ht.ne'] using hq i⟩
  have h : range V ⊆ insert (V i) A := by
    rintro _ ⟨k,rfl⟩
    by_cases he : k = i
    · simp [he]
    · exact mem_insert_of_mem _ (hstay k he)
  have hx := convexHull_mono h hy
  rw [convexHull_insert hn, hA.convexHull_eq, mem_convexJoin] at hx
  obtain ⟨_,rfl,u,hu,a,b,ha,hb,hab,he⟩ := hx
  have he' : R • (a • V i + b • u) = y-z := by rw [he, smul_inv_smul₀ hR.ne']
  let d := t+R*b
  have hd : 0 < d := by unfold d; positivity
  have hi : q i = d • V i - (R*b) • u := by
    simp only [q, Function.update_self]
    rw [show (t+R) • V i + z - y = (t+R) • V i - (y-z) by abel, ← he',
      show a = 1-b by linarith]
    unfold d
    module
  have hm : t/d + (R*b)/d = 1 := by rw [← add_div]; exact div_self hd.ne'
  have hv := hs (hq i) (show t • u ∈ S from hu) (div_nonneg ht.le hd.le)
    (div_nonneg (mul_nonneg hR.le hb) hd.le) hm
  rw [hi, smul_sub, smul_smul, smul_smul, smul_smul, div_mul_cancel₀ _ hd.ne',
    show t/d*(R*b) = (R*b)/d*t by ring, sub_add_cancel] at hv
  exact hv

theorem fit [Finite κ] (V : ι → ℂ) (y : κ → ℂ) (hV : (interior (convexHull ℝ (range V))).Nonempty) :
    ∃ (R : ℝ) (z : ℂ), 0 < R ∧ ∀ j, R⁻¹ • (y j - z) ∈ convexHull ℝ (range V) := by
  obtain ⟨c,hc⟩ := hV
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hc)
  obtain ⟨b,hb⟩ := Finite.exists_le (fun j => ‖y j‖)
  let R := (|b|+1)/δ
  have hr : 0 < R := by unfold R; positivity
  refine ⟨R, -(R • c), hr, fun j => hball ?_⟩
  rw [Metric.mem_ball, sub_neg_eq_add, smul_add, inv_smul_smul₀ hr.ne', dist_eq_norm,
    add_sub_cancel_right, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr),
    inv_mul_lt_iff₀ hr]
  change ‖y j‖ < (|b|+1)/δ * δ
  rw [div_mul_cancel₀ _ hδ.ne']
  exact ((hb j).trans (le_abs_self b)).trans_lt (lt_add_one _)

end ZilberPink.Spectrum.Gather

/-!
## Width costs in gathering

Translate by the negative of the gathered position. The new
pole and all the original poles then lie in the convex hull of
the configuration obtained by replacing just one pole.
-/

namespace ZilberPink.Spectrum
open Tensor
noncomputable section
variable {K : Type*} [Field K] [NumberField K]

/-- The size-two label recovers width homogeneity from price homogeneity. -/
theorem ModularFamily.width_scale {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {W : Config X → ℝ} (F : ModularFamily K W) (hw : ∀ C, 0 ≤ W C)
    (hd : ∀ x y, W (Config.pair x y) = dist x y) (hm : F.IsMinimal)
    (t : ℝ) (ht : 0 ≤ t) (C : Config X) :
    W (C.move (t • ·)) = t * W C := by
  have h := F.homogeneous_of_minimal hw hd hm t ht C 2
  simp only [SpectralFamily.prices, map_ofNat, ← mul_assoc] at h
  exact mul_right_cancel₀ (Real.log_pos (by norm_num)).ne' h

/-- The width charged by adding the new pole is bounded by
the width after updating the corresponding old pole. -/
theorem SpectralFamily.gather_charge {ι : Type} [Fintype ι] [DecidableEq ι] [Nontrivial ι]
    {m : OrderKind} {W : Config ℂ → ℝ} (F : SpectralFamily K m W)
    (hw : ∀ C, 0 ≤ W C) (hd : ∀ x y, W (Config.pair x y) = dist x y)
    (V : ι → ℂ) (i : ι) {t R : ℝ} {y z : ℂ} (ht : 0 < t) (hR : 0 < R)
    (hy : R⁻¹ • (y-z) ∈ convexHull ℝ (Set.range V)) :
    W (Config.of (Option.rec ((t+R) • V i + z) (fun k => t • V k + y) : Option ι → ℂ)) ≤
      W (Config.of (Function.update (fun k => t • V k) i ((t+R) • V i + z - y))) := by
  let p : Option ι → ℂ := Option.rec ((t+R) • V i + z) (fun k => t • V k + y)
  let q := Function.update (fun k => t • V k) i ((t+R) • V i + z - y)
  change W (Config.of p) ≤ W (Config.of q)
  rw [← F.width_translate hw hd (Config.of p) (-y)]
  apply F.width_le_of_hull hw hd (fun k => p k + -y) q
  rintro (_ | j)
  · exact subset_convexHull _ _ ⟨i, by simp [q,p,sub_eq_add_neg]⟩
  change t • V j + y + -y ∈ convexHull ℝ (Set.range q)
  rw [add_neg_cancel_right]
  exact Gather.move_pole V i ht hR hy j

end
end ZilberPink.Spectrum

/-!
## The limiting bound for gathering indices

A quadratic upper tangent controls the width increment at an
individual pole. After summation, the translation term vanishes
and the radial term cancels the initial width. The remaining
linear term approximates the width of the gathered positions.
-/

namespace ZilberPink.Spectrum.SpectralFamily
open Filter Tensor
open scoped InnerProductSpace Topology
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nontrivial ι] {κ : Type*}
    {K : Type*} [Field K] [NumberField K] {m : OrderKind} {W : Config ℂ → ℝ}
    (F : SpectralFamily K m W) (hw : ∀ C, 0 ≤ W C) (hd : ∀ x y, W (Config.pair x y) = dist x y)
    (hh : ∀ (t : ℝ), 0 ≤ t → ∀ C, W (C.move (t • ·)) = t * W C)

include hh in
private theorem pole_increment {V g : EuclideanSpace ℂ ι} {L : ℝ}
    (h : ∀ u, W (Config.of (V+u).ofLp) ≤ W (Config.of V.ofLp) + ⟪g,u⟫_ℝ + L * ‖u‖^2)
    (i : ι) (a : ℂ) {t : ℝ} (ht : 0 < t) :
    W (Config.of (Function.update (fun k => t • V k) i (t • V i + a))) - t * W (Config.of V.ofLp)
      ≤ ⟪g i,a⟫_ℝ + L * ‖a‖^2 / t := by
  let u := EuclideanSpace.single i a
  have heq : Function.update (fun k => t • V k) i (t • V i + a) =
      (fun k => t • (V+t⁻¹ • u) k) := by
    funext j
    change _ = t • (V j + t⁻¹ • u j)
    rw [smul_add, smul_inv_smul₀ ht.ne']
    by_cases hj : j = i
    · subst j; simp [u]
    · simp [hj,u]
  have hi : ⟪g,u⟫_ℝ = ⟪g i,a⟫_ℝ := by
    simp [u,PiLp.inner_apply,apply_ite]
  have hn : ‖u‖ = ‖a‖ := PiLp.norm_single _ _ _ _
  rw [heq]
  change W ((Config.of (V+t⁻¹ • u).ofLp).move (t • ·)) - _ ≤ _
  rw [hh t ht.le, sub_le_iff_le_add]
  refine (mul_le_mul_of_nonneg_left (h (t⁻¹ • u)) ht.le).trans_eq ?_
  rw [real_inner_smul_right,hi,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ht),hn]
  field_simp
  ring

omit [Nontrivial ι] [DecidableEq ι] in
private theorem gather_linear (V g : EuclideanSpace ℂ ι) (hg : ∑ i, g i = 0)
    (x : κ → ℂ) (I : ι → Finset κ) (d : ℕ) (hI : ∀ i, (I i).card = d) (R : ℝ) (z : ℂ) :
    ∑ i, ∑ j ∈ I i, ⟪g i,R • V i + z - x j⟫_ℝ =
      R * d * ⟪g,V⟫_ℝ - ⟪g,WithLp.toLp 2 (fun i => ∑ j ∈ I i, x j)⟫_ℝ := by
  have hz : ∑ i, ⟪g i,z⟫_ℝ = 0 := by rw [← sum_inner,hg,inner_zero_left]
  simp only [PiLp.inner_apply,inner_sub_right,inner_add_right,real_inner_smul_right,
    Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hI, ← Finset.mul_sum,
    hz, mul_zero, add_zero, inner_sum]
  ring

include F hw hd hh in
/-- Pass from the gathering inequalities with displaced poles
to the width of the sums of the selected positions. The shift
and radial allowance must be independent of the dilation parameter. -/
theorem gather_limit (hι : 3 ≤ Fintype.card ι)
    (x : κ → ℂ) (I : ι → Finset κ) (d : ℕ) (hI : ∀ i, (I i).card = d) (H : ℝ)
    (hbound : ∀ V : ι → ℂ, (interior (convexHull ℝ (Set.range V))).Nonempty →
      ∃ (R : ℝ) (z : ℂ), 0 < R ∧ ∀ t : ℝ, 0 < t →
        R * d * W (Config.of V) ≤ H + ∑ i, ∑ j ∈ I i,
          (W (Config.of (Function.update (fun k => t • V k) i ((t+R) • V i + z - x j))) - t * W (Config.of V))) :
    W (Config.of (fun i => ∑ j ∈ I i, x j)) ≤ H := by
  let X := WithLp.toLp 2 (fun i => ∑ j ∈ I i, x j)
  refine le_of_forall_pos_le_add fun ε he => ?_
  obtain ⟨V,hfull,g,L,_,hup,hrad,hX,hg⟩ := F.width_tangent_full hw hd hh hι X he
  obtain ⟨R,z,_,hb⟩ := hbound V.ofLp hfull
  let a i j := R • V i + z - x j
  let A := ∑ i, ∑ j ∈ I i, L * ‖a i j‖^2
  have hlin : ∑ i, ∑ j ∈ I i, ⟪g i,a i j⟫_ℝ = R*d*W (Config.of V.ofLp) - ⟪g,X⟫_ℝ := by
    rw [← hrad]
    exact gather_linear V g hg x I d hI R z
  have ht (t : ℝ) (ht : 0 < t) : ⟪g,X⟫_ℝ ≤ H + A/t := by
    have hsum : R*d*W (Config.of V.ofLp) ≤ H + ∑ i, ∑ j ∈ I i, (⟪g i,a i j⟫_ℝ + L*‖a i j‖^2/t) := by
      refine (hb t ht).trans (add_le_add_right (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_) H)
      rw [show (t+R) • V i + z - x j = t • V i + a i j by unfold a; rw [add_smul]; abel]
      exact pole_increment hh hup i (a i j) ht
    simp only [Finset.sum_add_distrib, ← Finset.sum_div, hlin] at hsum
    unfold A
    linarith only [hsum]
  have hlim : Tendsto (fun t : ℝ => H + A / t) atTop (𝓝 H) := by
    simpa using (tendsto_id.const_div_atTop A).const_add H
  have hle := ge_of_tendsto hlim ((eventually_gt_atTop (0:ℝ)).mono ht)
  exact sub_le_iff_le_add.mp (hX.trans hle)

end
end ZilberPink.Spectrum.SpectralFamily
