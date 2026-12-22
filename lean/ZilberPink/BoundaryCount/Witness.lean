import ZilberPink.AAFEnd
import ZilberPink.ACBPower
import ZilberPink.BKUJointRestriction
import ZilberPink.BoundaryCount.Adjoint
import ZilberPink.BoundaryCount.Classes
import ZilberPink.BoundaryCount.Functions
import ZilberPink.PointBounds.Curves

/-!
# Reading a grading projector as an integral Hodge class
-/

namespace ZilberPink.Coordinates.RationalAdvance
open Set Matrix EndHodge GradingProjector
noncomputable section
variable {r : ℕ} {a : Fin r → ℤ} {w : ℤ} {Q : Matrix (Fin r) (Fin r) ℚ} {B : Mat r}
    {R : Submodule ℂ (Mat r)}

theorem projector_middle (hB : Polarized w a Q B)
    (P : Projector (form Q) (subspace R))
    (hr : RationalSpace R) (hc : GradingLie.Closed R) (hg : grade w a B ∈ R)
    (d : ℤ) (hd : d ≠ 0) (hi : FixedSpan.Integral ((d:ℂ) • P.val)) :
    let v := pack ((d:ℂ) • P.val)
    WeightDescent.Integral v ∧ v ∈ step (label (label a)) (action (action B)) 0 ∧
      (pairing (form (form Q)) v v).re ≤ ((d.natAbs*r:ℕ):ℝ)^2 := by
  intro v
  refine ⟨fun i => hi (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2,?_,?_⟩
  · have hh := EndHodge.polarized hB
    have h : (d:ℂ) ≠ 0 := by exact_mod_cast hd
    exact piece_le_step le_rfl ((balanced_single (EndHodge.polarized hh).basis v).mp
      ((balanced_vector hh h P.val).mpr (P.commute hB hr hc hg)))
  · simpa only [vector,Tensor.pair_singleWord] using projector_norm hB P d

end
end ZilberPink.Coordinates.RationalAdvance

namespace ZilberPink.Coordinates.Variation
open Matrix Set RationalAdvance EndHodge
noncomputable section
variable {B : ModelObj} {r : ℕ} (V : Variation B.M r)

theorem moving_rank_of_loss (x : B.X) {y : B.X} (hy : V.highOrbitLoss y) :
    2 ≤ V.monodromyOrbitRank x := by
  rw [V.monodromyOrbitRank_constant x y]
  obtain ⟨R,P,hr,hc,hg,ha,_⟩ := V.lossCost_spec hy
  have h := (V.near_moving_loss y).self.2 _ hr hc hg
  have hf := Filtered.rank_nonneg (parabolicSpace V.label (V.H y y))
    (R ⊓ lieSpace (V.rational_algebraicMonodromy y))
  linarith

theorem short_path_columns {x y : B.X} (γ : Path (B.M.point x) (B.M.point y))
    (hx : V.highOrbitLoss x) (U : ℕ)
    (hh : ∀ v : Vec ((r*r)*(r*r)), WeightDescent.Integral v →
      v ∈ step (EndHodge.label (EndHodge.label V.label)) (action (action (V.transportedFrame γ).val)) 0 →
      (pairing (form (form (V.Q y))) v v).re ≤ ((V.lossCost x*r:ℕ):ℝ)^2 →
      ‖v‖ ≤ U) :
    let N := lieSpace (V.rational_algebraicMonodromy y)
    let D := (V.transportedFrame γ).val
    ∃ Z : Fin (r*r) → Matrix (Fin r) (Fin r) ℤ,
      let S := Submodule.span ℂ (range (fun j => (Z j).map (Int.castRingHom ℂ)))
      (∀ i j k, ‖(Z i j k : ℂ)‖ ≤ U) ∧ grade V.weight V.label D ∈ S ∧
        grade V.weight V.label D - grade V.weight V.label (V.H y y) ∈ N ∧
        Filtered.rank (parabolicSpace V.label D) (S ⊓ N) + 2 ≤ V.monodromyOrbitRank y := by
  obtain ⟨R,P,hr,hc,hg,ha,d,hd,hn,hi⟩ := path_cert V γ (V.lossCost_spec hx)
  obtain ⟨hi',hg',hq⟩ := projector_middle (V.polarized_transportedFrame γ) P hr hc hg d hd hi
  let v := pack ((d:ℂ) • P.val)
  have hb : ‖v‖ ≤ U := hh _ hi' hg' (hq.trans (by gcongr))
  obtain ⟨Z,hZ,hb'⟩ := span_of_cleared_columns P hd hi (H:=U) (fun i j => by
    simpa only [v,pack_index] using (norm_le_pi_norm v (Segre.index i j)).trans hb)
  obtain ⟨h,h'⟩ := V.transported_moving_loss y γ
  have ht := h' _ hr hc hg _ le_rfl
  refine ⟨Z,?_⟩
  dsimp only
  rw [hZ]
  exact ⟨hb',hg,h,by linarith⟩

end
end ZilberPink.Coordinates.Variation
/-!
# Growth of integral witnesses independent of distance to the boundary
-/

namespace ZilberPink.Coordinates.Variation
open Matrix Set RationalAdvance HodgeMinors SectorPlot EndHodge
open scoped Topology
noncomputable section
variable {B : ModelObj} {r : ℕ} {V : Variation B.M r} {y : B.X}
    {p : ℂ} {b : ℝ} {g : ℂ → B.X} {T : RationalChange r}
    {D : V.LogDisk p b g y T} {A : ℂ → Mat r}

private theorem strip_re_im (t : ℂ) {C : ℝ} (ht : t ∈ sector 4 (2*Real.pi*C)) :
    C ≤ (-(turn⁻¹*t)).im ∧ |(-(turn⁻¹*t)).re| ≤ 4 := by
  let z := -(turn⁻¹*t)
  have hz : turn*z = -t := by simp [z,turn_ne]
  have hr : 2*Real.pi*z.im = t.re := by
    have he := congrArg Complex.re hz
    simpa [turn,Complex.mul_re,Complex.mul_im] using he
  have hi : 2*Real.pi*z.re = -t.im := by
    have he := congrArg Complex.im hz
    simpa [turn,Complex.mul_re,Complex.mul_im] using he
  have hp : 1 ≤ 2*Real.pi := by linarith only [Real.pi_gt_three]
  change C ≤ z.im ∧ |z.re| ≤ 4
  refine ⟨le_of_mul_le_mul_left (ht.2.trans_eq hr.symm) (by positivity),?_⟩
  have he := congrArg abs hi
  rw [abs_mul,abs_of_pos (by positivity : 0 < 2*Real.pi),abs_neg] at he
  exact (le_mul_of_one_le_left (abs_nonneg _) hp).trans (he.le.trans ht.1)

/-- A certificate has spanning columns of size polynomial in the clearing
denominator throughout the sector, without a logarithmic cutoff. -/
theorem LogDisk.Lift.short_columns (h : D.Lift A) :
    ∃ R : ℝ, ∃ C m : ℕ, ∀ t ∈ sector 4 R, ∀ (x : B.X)
      (γ : Path (B.M.point x) (B.M.point y)), (V.transportedFrame γ).val = A (-(turn⁻¹*t)) →
      V.highOrbitLoss x →
      let F := (V.transportedFrame γ).val
      let N := lieSpace (V.rational_algebraicMonodromy y)
      ∃ Z : Fin (r*r) → Matrix (Fin r) (Fin r) ℤ,
        let S := Submodule.span ℂ (range (fun j => (Z j).map (Int.castRingHom ℂ)))
        (∀ i j k, ‖(Z i j k : ℂ)‖ ≤ (C*(1+V.lossCost x*r)^m:ℕ)) ∧
        grade V.weight V.label F ∈ S ∧ grade V.weight V.label F - grade V.weight V.label (V.H y y) ∈ N ∧
        Filtered.rank (parabolicSpace V.label F) (S ⊓ N) + 2 ≤ V.monodromyOrbitRank y := by
  let W := h.framed.endomorphisms.endomorphisms
  obtain ⟨C,m,hC,hb⟩ := W.shift.strip_bounds W.nilp W.rational (p:=0) rfl W.analytic W.det
    W.branches W.lowers 4
  refine ⟨2*Real.pi*C,⌈C⌉₊,2*m,?_⟩
  intro t ht x γ he hx
  apply V.short_path_columns γ hx
  intro v hv ha hl
  rw [he] at ha
  let k := (1+V.lossCost x*r:ℕ)
  have hk : (1:ℝ) ≤ k := by exact_mod_cast Nat.le_add_right 1 (V.lossCost x*r)
  have hh : ((V.lossCost x*r:ℕ):ℝ) ≤ k := by exact_mod_cast Nat.le_add_left (V.lossCost x*r) 1
  obtain ⟨hi,hr⟩ := strip_re_im t ht
  have hz := (hb _ hi hr ((k:ℝ)^2) (one_le_pow₀ hk) v hv ha (hl.trans (by gcongr))).1
  refine hz.trans ?_
  change _ ≤ (↑(⌈C⌉₊*k^(2*m)) : ℝ)
  rw [Nat.cast_mul,Nat.cast_pow,pow_mul]
  exact mul_le_mul_of_nonneg_right (Nat.le_ceil C) (by positivity)

/-- One system of incidence equations works for the entire strip.
The chart center and the current point may arrive by different paths. -/
theorem LogDisk.Lift.strip_witness (h : D.Lift A) {q : ℕ}
    (hm : V.monodromyOrbitRank y = (q:ℤ)+2)
    {u : B.X} (η : Path (B.M.point u) (B.M.point y)) (P : Mat r →ₗ[ℂ] Vec (q+2)) :
    let N := lieSpace (V.rational_algebraicMonodromy y)
    let X := (V.transportedFrame η).val
    let F := FlagGerm.family N V.weight V.label X P FlagGerm.slot q (V.transportedFrame η).property
    ∃ R B₀ : ℝ, ∃ m : ℕ, ∀ (k : ℕ) H, B₀ ≤ H → ∀ t ∈ sector 4 R,
      ∀ (x : B.X) (γ : Path (B.M.point x) (B.M.point y)) (U : Mat r),
      (V.transportedFrame γ).val = A (-(turn⁻¹*t)) →
      V.highOrbitLoss x → (V.lossCost x:ℝ) ≤ H^k →
      U.det ≠ 0 → (∀ i j, V.label j ≤ V.label i → U i j = (1:Mat r) i j) →
      (∀ i, step V.label (V.transportedFrame γ).val i = step V.label (X*U⁻¹) i) →
      ∃ w : Fin (FlagGerm.width r) → ℤ, (∀ j, ‖(w j:ℂ)‖ ≤ H^(1+k*m)) ∧
        Fin.append (fun j => (w j:ℂ)) (P (grade V.weight V.label (X*U⁻¹) - grade V.weight V.label X)) ∈ F.locus := by
  intro N X F
  obtain ⟨R,C,m,hc⟩ := h.short_columns
  refine ⟨R,max 1 ((C:ℝ)*(1+r)^m),m,?_⟩
  intro k H hH t ht x γ U he hx hk hU hl hf
  obtain ⟨Z,hZ,hg,hn,hr⟩ := hc t ht x γ he hx
  have h₁ : 1 ≤ H := (le_max_left ..).trans hH
  have h₂ : (C:ℝ)*(1+r)^m ≤ H := (le_max_right ..).trans hH
  have hs : (↑(C*(1+V.lossCost x*r)^m):ℝ) ≤ H^(1+k*m) := by
    push_cast
    have hl : 1+(V.lossCost x:ℝ)*r ≤ (1+r)*H^k := by
      have hh := mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg (α:=ℝ) r)
      linarith only [hh,one_le_pow₀ h₁ (n:=k)]
    calc
      _ ≤ C*((1+r)*H^k)^m := by gcongr
      _ = C*(1+r)^m*(H^k)^m := by rw [mul_pow,mul_assoc]
      _ ≤ H*(H^k)^m := mul_le_mul_of_nonneg_right h₂ (by positivity)
      _ = _ := by rw [pow_add,pow_one,pow_mul]
  refine ⟨FlagGerm.entries Z,fun i => (FlagGerm.entries_bound Z hZ i).trans hs,?_⟩
  apply (FlagGerm.mem_family ..).mpr
  unfold FlagGerm.Realizes
  rw [FlagGerm.columns_entries]
  refine ⟨(V.transportedFrame γ).val,U,(V.transportedFrame γ).property,hU,hl,hf,hg,?_,?_,rfl⟩
  · simpa using N.sub_mem hn (V.transported_moving_loss y η).1
  · exact (add_le_add_iff_right (2:ℤ)).mp (hr.trans_eq hm)

end
end ZilberPink.Coordinates.Variation

namespace ZilberPink.Energy.Hermitian.EndCover
open Set Filter
open scoped Topology

/-- The principal logarithm gives one lift for every parameter.
The real part tends to infinity and the imaginary part stays bounded. -/
theorem powerDisk_strip {r : ℝ} (hr : 0 < r) {n : ℕ} (hn : 0 < n)
    (L : ℝ) : ∃ U ∈ 𝓝[≠] (0:ℂ), ∀ z ∈ U, ∃ t : ℂ, |t.im| ≤ 4 ∧ L ≤ t.re ∧
        powerDisk 0 r n (Complex.exp (-t)) = z := by
  let F := max 0 L
  let B := r*Real.exp (-(F*n))
  have hp : 0 < B := mul_pos hr (Real.exp_pos _)
  refine ⟨Metric.ball 0 B ∩ {0}ᶜ,
    inter_mem (nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 hp)) self_mem_nhdsWithin,?_⟩
  rintro z ⟨hz,hnz⟩
  have hz' : ‖z‖ < B := by simpa using hz
  have h₀ : 0 < ‖z‖ := norm_pos_iff.mpr hnz
  let v := z/((r:ℂ)*Complex.I)
  have hv : ‖v‖ = ‖z‖/r := by simp [v,abs_of_pos hr]
  have hv' : 0 < ‖v‖ := hv.symm ▸ div_pos h₀ hr
  let t := -(Complex.log v) / (n:ℂ)
  have h₁ : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn' : (0:ℝ) < n := zero_lt_one.trans_le h₁
  have hn'' : (n:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hreal : t.re = -Real.log ‖v‖ / (n:ℝ) := by
    change (-(Complex.log v) / (↑(n:ℝ):ℂ)).re = _
    rw [Complex.div_ofReal_re,Complex.neg_re,Complex.log_re]
  have hi : |t.im| ≤ 4 := by
    change |(-(Complex.log v) / (↑(n:ℝ):ℂ)).im| ≤ 4
    rw [Complex.div_ofReal_im,Complex.neg_im,Complex.log_im,abs_div,abs_neg,abs_of_pos hn']
    exact (div_le_self (abs_nonneg _) h₁).trans ((Complex.abs_arg_le_pi v).trans Real.pi_le_four)
  have hg : F ≤ t.re := by
    rw [hreal,le_div_iff₀ hn']
    have ht : Real.log ‖v‖ ≤ -(F*n) := by
      rw [Real.log_le_iff_le_exp hv',hv,div_le_iff₀ hr,mul_comm]
      exact hz'.le
    linarith only [ht]
  refine ⟨t,hi,(le_max_right _ _).trans hg,?_⟩
  have hx : (n:ℂ)*(-t) = Complex.log v := by unfold t;field_simp
  rw [powerDisk,zero_add,←Complex.exp_nat_mul,hx,Complex.exp_log (norm_pos_iff.mp hv')]
  exact mul_div_cancel₀ _ (mul_ne_zero (by exact_mod_cast hr.ne') Complex.I_ne_zero)

end ZilberPink.Energy.Hermitian.EndCover
