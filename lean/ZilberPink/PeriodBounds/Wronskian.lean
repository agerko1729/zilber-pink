import ZilberPink.PeriodBounds.Forms
import ZilberPink.PeriodBounds.Jets

/-!
# The least-order nonzero Wronskian

A local generator of a projective map can be multiplied by a varying
scalar. At minimal total order its Wronskian changes by a pure power.
-/

namespace ZilberPink.Coordinates.Wronskian

open Set Filter Matrix
open scoped Topology Matrix.Norms.Elementwise
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {m : ℕ} {v w : E → Vec m} {x : E} {ω : E → E → ℂ} {c : E → ℂ}

abbrev Words (E : Type*) (m : ℕ) := Fin m → List E

def weight (J : Words E m) : ℕ := ∑ i, (J i).length

omit [NormedAddCommGroup E] [NormedSpace ℂ E] in
theorem weight_update (J : Words E m) (i : Fin m) {l : List E}
    (h : l.length < (J i).length) : weight (Function.update J i l) < weight J := by
  apply Finset.sum_lt_sum
  · intro j _
    by_cases e : j = i
    · subst j; simpa using h.le
    · simp [e]
  · exact ⟨i, Finset.mem_univ _, by simpa using h⟩

def frame (ω : E → E → ℂ) (v : E → Vec m) (J : Words E m) (x : E) : Mat m :=
  fun i j => jet ω v (J j) x i

def delta (v : E → Vec m) (J : Words E m) (x : E) : ℂ := (frame 0 v J x).det

/-- Minimality does not require the chosen determinant to be nonzero at the test point. -/
def Minimal (v : E → Vec m) (J : Words E m) (x : E) : Prop :=
  ∀ K : Words E m, weight K < weight J → delta v K x = 0

private def cofactor (M : Mat m) (i : Fin m) : Vec m →L[ℂ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u => (M.updateCol i u).det
      map_add' := det_updateCol_add M i
      map_smul' := det_updateCol_smul M i }

private theorem leading_map (hv : AnalyticAt ℂ v x) (hc : AnalyticAt ℂ c x)
    (hω : RegularAt ω x) (L : Vec m →L[ℂ] ℂ) (l : List E)
    (hz : ∀ k : List E, k.length < l.length → L (jet 0 v k x) = 0) :
    L (jet ω (fun t => c t • v t) l x) = c x * L (jet 0 v l x) := by
  have h := (jet_map L (hc.smul hv) hω l).eq_of_nhds
  have e : L ∘ (fun t => c t • v t) = fun t => c t • (L ∘ v) t := funext fun _ => L.map_smul ..
  have h' (k) := (jet_map L hv (regular_zero _) k).eq_of_nhds
  change jet ω (L ∘ (fun t => c t • v t)) l x = _ at h
  rw [e, leading hc ((L.analyticAt _).comp hv) hω l (fun k hk => (h' k).trans (hz k hk)),
    h' l] at h
  exact h.symm

private def mix (s : Finset (Fin m)) (u v : List E → Vec m) (J : Words E m) : Mat m :=
  fun i j => (if j ∈ s then u (J j) else v (J j)) i

/-- Transform the columns one by one. At each stage every lower-weight
determinant still vanishes, including those with a mixture of both kinds of columns. -/
theorem det_leading (hv : AnalyticAt ℂ v x) (hc : AnalyticAt ℂ c x)
    (hω : RegularAt ω x) {J : Words E m} (hm : Minimal v J x) :
    (frame ω (fun t => c t • v t) J x).det = c x ^ m * delta v J x := by
  let u := fun l => jet ω (fun t => c t • v t) l x
  let b := fun l => jet 0 v l x
  have H (s : Finset (Fin m)) (K : Words E m) (hk : weight K ≤ weight J) :
      (mix s u b K).det = c x ^ s.card * delta v K x := by
    induction s using Finset.induction_on generalizing K with
    | empty =>
      have he : mix ∅ u b K = frame 0 v K x := by ext; simp [mix, b, frame]
      simp [he, delta]
    | insert i s hi ih =>
      let M := mix s u b K
      have hreplace (l) : M.updateCol i (b l) = mix s u b (Function.update K i l) := by
        ext k j
        by_cases e : j = i
        · subst j; simp [M, updateCol, mix, hi]
        · simp [M, updateCol, mix, e]
      have hadd : M.updateCol i (u (K i)) = mix (insert i s) u b K := by
        ext k j
        by_cases e : j = i <;> simp [M, updateCol, mix, e]
      have hz (l : List E) (hl : l.length < (K i).length) : cofactor M i (b l) = 0 := by
        have he := (weight_update K i hl).trans_le hk
        change (M.updateCol i (b l)).det = 0
        rw [hreplace, ih _ he.le, hm _ he, mul_zero]
      have e := leading_map hv hc hω (cofactor M i) (K i) hz
      change (M.updateCol i (u (K i))).det = c x * (M.updateCol i (b (K i))).det at e
      rw [hadd, hreplace, Function.update_eq_self, ih K hk] at e
      rw [e, Finset.card_insert_of_notMem hi, pow_succ', mul_assoc]
  have e : mix Finset.univ u b J = frame ω (fun t => c t • v t) J x := by
    ext; simp [mix, frame, u]
  simpa only [e, Finset.card_univ, Fintype.card_fin] using H Finset.univ J le_rfl

theorem det_corrected (hv : AnalyticAt ℂ v x) (hω : RegularAt ω x)
    {J : Words E m} (hm : Minimal v J x) : (frame ω v J x).det = delta v J x := by
  simpa only [one_smul, one_pow, one_mul] using
    det_leading (c := fun _ => 1) hv analyticAt_const hω hm

/-- Subtract the logarithmic derivative of the Wronskian divided by the
number of columns. No choice of a root of the Wronskian is required. -/
def potential (v : E → Vec m) (J : Words E m) (a x : E) : ℂ :=
  -partialD a (delta v J) x / ((m : ℂ) * delta v J x)

def basisFrame (v : E → Vec m) (J : Words E m) : E → Mat m := frame (potential v J) v J

def connection (v : E → Vec m) (J : Words E m) (a x : E) : Mat m :=
  (basisFrame v J x)⁻¹ * step (potential v J) a (basisFrame v J) x

end
end ZilberPink.Coordinates.Wronskian

/-! ## One choice of derivative orders for a family of spanning germs -/

namespace ZilberPink.Coordinates.Wronskian
open Matrix Set Filter Module
open scoped Topology
noncomputable section
variable {d m : ℕ} {v : Vec d → Vec m} {J : Words (Vec d) m}

theorem exists_delta (hv : AnalyticAt ℂ v 0)
    (hf : ∀ S : Submodule ℂ (Vec m), (∀ᶠ t in 𝓝 0, v t ∈ S) → S = ⊤) :
    ∃ J : Words (Vec d) m, delta v J 0 ≠ 0 := by
  let w := fun l => jet 0 v l 0
  let S := Submodule.span ℂ (range w)
  have he : S = ⊤ := hf S (near_of_jets hv S S.closed_of_finiteDimensional
    (fun l => Submodule.subset_span (mem_range_self l)))
  obtain ⟨κ, g, b, hb⟩ := Module.exists_basis_of_span_of_flat w he
  let e := (Pi.basisFun ℂ (Fin m)).indexEquiv b
  let K := g ∘ e
  refine ⟨K, isUnit_iff_ne_zero.mp ((isUnit_iff_isUnit_det _).mp
    (linearIndependent_cols_iff_isUnit.mp ?_))⟩
  have hcol : (frame 0 v K 0).col = b ∘ e := by
    funext i
    change w (g (e i)) = b (e i)
    rw [hb]
  rw [hcol]
  exact b.linearIndependent.comp e e.injective

/-- An order-zero column is essential for the later incidence test. -/
theorem exists_empty (hn : v 0 ≠ 0) (hj : Minimal v J 0) (hu : delta v J 0 ≠ 0) :
    ∃ j, J j = [] := by
  by_contra! h
  let M := frame 0 v J 0
  have he : M.cramer (v 0) = 0 := by
    ext i
    have hh : M.updateCol i (v 0) = frame 0 v (Function.update J i []) 0 := by
      ext a b
      by_cases e : b = i
      · subst b; simp [updateCol, frame, jet]
      · simp [M, updateCol, frame, e]
    rw [cramer_apply, hh]
    exact hj _ (weight_update J i (List.length_pos_of_ne_nil (h i)))
  have hh := mulVec_cramer M (v 0)
  rw [he, mulVec_zero] at hh
  exact smul_ne_zero hu hn hh.symm

theorem choose_words {X : Type*} (v : X → Vec d → Vec m)
    (hn : ∀ x, v x 0 ≠ 0) (hex : ∃ x J, delta (v x) J 0 ≠ 0) :
    ∃ (J : Words (Vec d) m) (j : Fin m), J j = [] ∧
      (∃ x, delta (v x) J 0 ≠ 0) ∧ ∀ x, Minimal (v x) J 0 := by
  classical
  have hp : ∃ n, ∃ x K, weight K = n ∧ delta (v x) K 0 ≠ 0 := by
    obtain ⟨x, K, h⟩ := hex
    exact ⟨_, x, K, rfl, h⟩
  obtain ⟨x, K, he, hu⟩ := Nat.find_spec hp
  have hmin (y) : Minimal (v y) K 0 := by
    intro L hl
    by_contra h
    exact Nat.find_min hp (he ▸ hl) ⟨y, L, rfl, h⟩
  obtain ⟨j, hj⟩ := exists_empty (hn x) (hmin x) hu
  exact ⟨K, j, hj, ⟨x, hu⟩, hmin⟩

end
end ZilberPink.Coordinates.Wronskian

/-!
## Changing the marking and dilating the coordinates

The determinant identity holds even for a singular change of marking.
This lets us detect a rank drop by projecting a moving subspace to a
fixed coordinate space. To compare connection matrices we require
the new determinant to be nonzero.
-/

namespace ZilberPink.Coordinates.Wronskian
open Set Filter Matrix
open scoped Topology Matrix.Norms.Elementwise
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {m : ℕ} {v w : E → Vec m} {x b : E} {p : ℂ} {ω : E → E → ℂ}
  {c : E → ℂ} {A : Mat m} {J : Words E m}

theorem analytic_frame (hv : AnalyticAt ℂ v x) (hω : RegularAt ω x) (J : Words E m) :
    AnalyticAt ℂ (frame ω v J) x :=
  analyticAt_pi_iff.mpr fun i => analyticAt_pi_iff.mpr fun j =>
    analyticAt_pi_iff.mp (analytic_jet hv hω (J j)) i

theorem det_analytic {F : E → Mat m} (h : AnalyticAt ℂ F x) :
    AnalyticAt ℂ (fun t => (F t).det) x := by
  simp_rw [det_apply']
  exact Finset.analyticAt_fun_sum _ fun σ _ => analyticAt_const.mul
    (Finset.analyticAt_fun_prod _ fun i _ => analyticAt_pi_iff.mp (analyticAt_pi_iff.mp h (σ i)) i)

theorem analytic_delta (hv : AnalyticAt ℂ v x) (J : Words E m) : AnalyticAt ℂ (delta v J) x :=
  det_analytic (analytic_frame hv (regular_zero _) J)

theorem regular_potential (hm : 0 < m) (hv : AnalyticAt ℂ v x) (hn : delta v J x ≠ 0) :
    RegularAt (potential v J) x := fun a =>
  (analytic_partial (analytic_delta hv J) a).neg.div (analyticAt_const.mul (analytic_delta hv J))
    (mul_ne_zero (Nat.cast_ne_zero.mpr hm.ne') hn)

theorem det_basis (hm : 0 < m) (hv : AnalyticAt ℂ v x) (hn : delta v J x ≠ 0) (hj : Minimal v J x) :
    (basisFrame v J x).det = delta v J x :=
  det_corrected hv (regular_potential hm hv hn) hj

theorem analytic_connection (hm : 0 < m) (hv : AnalyticAt ℂ v x) (hn : delta v J x ≠ 0)
    (hj : Minimal v J x) (a : E) : AnalyticAt ℂ (connection v J a) x := by
  have hω := regular_potential hm hv hn
  have hF : AnalyticAt ℂ (basisFrame v J) x := analytic_frame hv hω J
  have hu : (basisFrame v J x).det ≠ 0 := by rwa [det_basis hm hv hn hj]
  have h₁ := (analytic_inv_frame_at hu).comp hF
  have h₂ := analytic_step hF hω a
  apply analyticAt_pi_iff.mpr
  intro i
  apply analyticAt_pi_iff.mpr
  intro j
  simp only [connection, Matrix.mul_apply]
  exact Finset.analyticAt_fun_sum Finset.univ fun k _ =>
    (analyticAt_pi_iff.mp (analyticAt_pi_iff.mp h₁ i) k).mul
      (analyticAt_pi_iff.mp (analyticAt_pi_iff.mp h₂ k) j)

def dilation (J : Words E m) (p : ℂ) : Mat m := Matrix.diagonal (fun j => p^(J j).length)

def act (A : Mat m) : Vec m →L[ℂ] Vec m := A.mulVecLin.toContinuousLinearMap

theorem frame_eq {η : E → E → ℂ} {t : E} {q : ℂ}
    (h : ∀ j, jet ω w (J j) x = (p^(J j).length * q) • act A (jet η v (J j) t)) :
    frame ω w J x = q • (A * frame η v J t * dilation J p) := by
  ext i j
  rw [Matrix.smul_apply, dilation, Matrix.mul_diagonal]
  change jet ω w (J j) x i = q * (act A (jet η v (J j) t) i * _)
  rw [h j, Pi.smul_apply, smul_eq_mul]
  ring

theorem delta_linear (A : Mat m) (b : E) (p : ℂ) (hv : AnalyticAt ℂ v (shift b p x))
    (J : Words E m) :
    delta (act A ∘ (v ∘ shift b p)) J x =
      A.det * delta v J (shift b p x) * (dilation J p).det := by
  have h (j) : jet 0 (act A ∘ (v ∘ shift b p)) (J j) x =
      (p^(J j).length * 1) • act A (jet 0 v (J j) (shift b p x)) := by
    rw [(jet_map _ (hv.comp (analytic_shift b p x)) (regular_zero _) _).eq_of_nhds,
      Function.comp_apply, (jet_shift b p hv _).eq_of_nhds, map_smul, mul_one]
  rw [delta, frame_eq h, one_smul, det_mul, det_mul]
  rfl

theorem delta_change (hv : AnalyticAt ℂ v (shift b p x)) (hc : AnalyticAt ℂ c x)
    (he : w =ᶠ[𝓝 x] fun t => c t • act A (v (shift b p t))) (hj : Minimal v J (shift b p x)) :
    delta w J x = c x ^ m * (A.det * delta v J (shift b p x) * (dilation J p).det) := by
  let u := act A ∘ (v ∘ shift b p)
  have hu : AnalyticAt ℂ u x := ((act A).analyticAt _).comp (hv.comp (analytic_shift b p x))
  have hm : Minimal u J x := by
    intro K hk
    rw [show delta u K x = _ from delta_linear A b p hv K, hj K hk, mul_zero, zero_mul]
  have eq : frame 0 w J x = frame 0 (fun t => c t • u t) J x := by
    ext i j
    exact congrFun (jet_congr (ω := 0) he (fun _ => .rfl) (J j)).eq_of_nhds i
  rw [delta, eq, det_leading hu hc (regular_zero _) hm, delta_linear A b p hv J]

theorem minimal_change (hv : AnalyticAt ℂ v (shift b p x)) (hc : AnalyticAt ℂ c x)
    (he : w =ᶠ[𝓝 x] fun t => c t • act A (v (shift b p t))) (hj : Minimal v J (shift b p x)) :
    Minimal w J x := by
  intro K hk
  rw [delta_change hv hc he (fun L hl => hj L (hl.trans hk)), hj K hk, mul_zero, zero_mul, mul_zero]

omit [NormedAddCommGroup E] [NormedSpace ℂ E] in
theorem dilation_ne (J : Words E m) (hp : p ≠ 0) : (dilation J p).det ≠ 0 := by
  rw [dilation, Matrix.det_diagonal]
  exact Finset.prod_ne_zero_iff.mpr fun _ _ => pow_ne_zero _ hp

omit [NormedAddCommGroup E] [NormedSpace ℂ E] in
@[simp] theorem dilation_one (J : Words E m) : dilation J 1 = 1 := by
  simp [dilation]

private theorem log_change {D D' : E → ℂ} {q : ℂ} (hm : 0 < m)
    (hc : AnalyticAt ℂ c x) (hD : AnalyticAt ℂ D (shift b p x))
    (he : D' =ᶠ[𝓝 x] fun t => c t ^ m * (q * D (shift b p t)))
    (hn : D' x ≠ 0) (a : E) :
    partialD a c x + (-partialD a D' x / ((m:ℂ) * D' x)) * c x =
      p * c x * (-partialD a D (shift b p x) / ((m:ℂ) * D (shift b p x))) := by
  have hd := (hD.comp (analytic_shift b p x)).differentiableAt.hasFDerivAt
  have hr := ((hc.differentiableAt.hasFDerivAt.pow m).mul (hd.const_mul q)).fderiv
  have hr' : partialD a D' x = c x ^ m * (q * (p * partialD a D (shift b p x))) +
      (q * D (shift b p x)) * ((m : ℂ) * c x ^ (m-1) * partialD a c x) := by
    unfold partialD
    rw [he.fderiv_eq]
    change fderiv ℂ ((fun t => c t ^ m) * (fun t => q * (D ∘ shift b p) t)) x a = _
    rw [hr]
    have hy := partial_shift b p a hD.differentiableAt
    unfold partialD at hy
    simp [hy, nsmul_eq_mul]
  have hh : D' x = _ := he.eq_of_nhds
  have hd' : D (shift b p x) ≠ 0 := by intro h; apply hn; rw [hh, h, mul_zero, mul_zero]
  have hm' : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hpw : c x ^ m = c x ^ (m-1) * c x := (by rw [← pow_succ, Nat.sub_add_cancel hm])
  field_simp
  rw [hr', hh, hpw]
  ring

theorem potential_change (hm : 0 < m) (hv : AnalyticAt ℂ v (shift b p x))
    (hc : AnalyticAt ℂ c x) (he : w =ᶠ[𝓝 x] fun t => c t • act A (v (shift b p t)))
    (hj : ∀ᶠ t in 𝓝 (shift b p x), Minimal v J t) (hn : delta w J x ≠ 0) (a : E) :
    step (potential w J) a c =ᶠ[𝓝 x] fun t => p * c t * potential v J a (shift b p t) := by
  have hs := analytic_shift b p x
  have hw : AnalyticAt ℂ w x :=
    (hc.smul (((act A).analyticAt _).comp (hv.comp hs))).congr he.symm
  have hd : delta w J =ᶠ[𝓝 x] fun t =>
      c t ^ m * ((A.det * (dilation J p).det) * delta v J (shift b p t)) := by
    filter_upwards [hs.continuousAt.eventually (hv.eventually_analyticAt.and hj),
      hc.eventually_analyticAt, he.eventually_nhds] with t h k l
    rw [delta_change h.1 k l h.2, mul_right_comm]
  filter_upwards [hs.continuousAt.eventually hv.eventually_analyticAt, hc.eventually_analyticAt,
    hd.eventually_nhds, (analytic_delta hw J).continuousAt.eventually_ne hn] with t h k l n
  exact log_change hm k (analytic_delta h J) l n a

private theorem corrected_change {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [CompleteSpace F] {f g : E → F} {L : F →L[ℂ] F}
    (hm : 0 < m) (hv : AnalyticAt ℂ v (shift b p x)) (hc : AnalyticAt ℂ c x)
    (he : w =ᶠ[𝓝 x] fun t => c t • act A (v (shift b p t)))
    (hj : ∀ᶠ t in 𝓝 (shift b p x), Minimal v J t) (hn : delta w J x ≠ 0)
    (hf : AnalyticAt ℂ f (shift b p x)) (hg : g =ᶠ[𝓝 x] fun t => c t • L (f (shift b p t)))
    (l : List E) : jet (potential w J) g l =ᶠ[𝓝 x]
      fun t => (p^l.length * c t) • L (jet (potential v J) f l (shift b p t)) := by
  have hs := analytic_shift b p x
  have hw : AnalyticAt ℂ w x :=
    (hc.smul (((act A).analyticAt _).comp (hv.comp hs))).congr he.symm
  have hvn : delta v J (shift b p x) ≠ 0 := by
    intro h
    apply hn
    rw [delta_change hv hc he hj.self_of_nhds, h, mul_zero, zero_mul, mul_zero]
  have hω := regular_potential hm hw hn
  have hη := regular_potential hm hv hvn
  have h₁ := jet_congr (ω := potential w J) hg (fun _ => .rfl) l
  have h₂ := jet_change b p hc ((L.analyticAt _).comp hf) hω hη
    (potential_change hm hv hc he hj hn) l
  have h₃ := jet_map L hf hη l
  filter_upwards [h₁.trans h₂, hs.continuousAt.eventually h₃] with t ht ht'
  exact ht.trans (congrArg (fun u => (p^l.length * c t) • u) ht')

theorem basis_change (hm : 0 < m) (hv : AnalyticAt ℂ v (shift b p x))
    (hc : AnalyticAt ℂ c x) (he : w =ᶠ[𝓝 x] fun t => c t • act A (v (shift b p t)))
    (hj : ∀ᶠ t in 𝓝 (shift b p x), Minimal v J t) (hn : delta w J x ≠ 0) :
    basisFrame w J =ᶠ[𝓝 x] fun t => c t • (A * basisFrame v J (shift b p t) * dilation J p) := by
  have H (j) := corrected_change hm hv hc he hj hn hv he (J j)
  filter_upwards [eventually_all.mpr H] with t h
  exact frame_eq h

open EndHodge in
/-- For a dilation by p, conjugate by the diagonal of column weights.
For p = 1 this gives invariance under projective changes of marking. -/
theorem connection_change (hm : 0 < m) (hv : AnalyticAt ℂ v (shift b p x))
    (hc : AnalyticAt ℂ c x) (he : w =ᶠ[𝓝 x] fun t => c t • act A (v (shift b p t)))
    (hj : ∀ᶠ t in 𝓝 (shift b p x), Minimal v J t) (hn : delta w J x ≠ 0) (a : E) :
    dilation J p * connection w J a x = p • (connection v J a (shift b p x) * dilation J p) := by
  let D := dilation J p
  let y := shift b p x
  have hw : AnalyticAt ℂ w x :=
    (hc.smul (((act A).analyticAt _).comp (hv.comp (analytic_shift b p x)))).congr he.symm
  have hh := delta_change hv hc he hj.self_of_nhds
  have hne : c x ^ m * (A.det * delta v J y * D.det) ≠ 0 := hh ▸ hn
  have hu := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hne).2).1)
  have hV : IsUnit (basisFrame v J y).det := by
    rw [det_basis hm hv hu.2 hj.self_of_nhds]; exact isUnit_iff_ne_zero.mpr hu.2
  have hW : IsUnit (basisFrame w J x).det := by
    rw [det_basis hm hw hn (minimal_change hv hc he hj.self_of_nhds)]; exact isUnit_iff_ne_zero.mpr hn
  let L := (sandwich A D).toContinuousLinearMap
  have hB := basis_change hm hv hc he hj hn
  have hb := corrected_change (L := L) (f := basisFrame v J) hm hv hc he hj hn
    (analytic_frame hv (regular_potential hm hv hu.2) J) hB [a]
  have hstep : step (potential w J) a (basisFrame w J) x =
      (p * c x) • (A * step (potential v J) a (basisFrame v J) y * D) := by
    have ht := hb.eq_of_nhds
    simp only [jet, List.length_singleton, pow_one] at ht
    exact ht
  let U := c x • (A * basisFrame v J y)
  have hU : IsUnit U.det := by
    rw [show U = c x • (A * basisFrame v J y) from rfl, det_smul, det_mul, Fintype.card_fin]
    exact (isUnit_iff_ne_zero.mpr (mul_ne_zero_iff.mp hne).1).mul ((isUnit_iff_ne_zero.mpr hu.1).mul hV)
  apply ((isUnit_iff_isUnit_det U).mpr hU).mul_left_cancel
  change U * (D * _) = U * (p • (connection v J a y * D))
  have heq : U * D = basisFrame w J x := by rw [hB.eq_of_nhds, smul_mul_assoc]
  rw [← mul_assoc, heq, connection, mul_nonsing_inv_cancel_left _ _ hW, hstep, connection]
  simp only [U, mul_smul_comm, smul_mul_assoc, mul_assoc, mul_nonsing_inv_cancel_left _ _ hV, smul_smul]

end
end ZilberPink.Coordinates.Wronskian
