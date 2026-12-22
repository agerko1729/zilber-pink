import ZilberPink.EllipticPeriods.VectorJets
import ZilberPink.Elliptic.Norm

/-!
# A common number field for the center and two speeds
-/

namespace ZilberPink.Schneider.ExpPeriod.Vector

open Filter Curve RatioLog IntermediateField
noncomputable section

private theorem common_denominator {K : Type} [Field K] {m : ℕ} (L : List K) (h : ∀ x ∈ L, RatioLog.Scaled x m) :
    ∃ a : ℕ, 0 < a ∧ a ≤ 2^(L.length*m) ∧ ∀ x ∈ L, Sized ((a:K)*x) (L.length*m) := by
  induction L with
  | nil => exact ⟨1,by decide,by simp,by simp⟩
  | cons x L ih =>
    obtain ⟨a,ha,ha',ha''⟩ := h x List.mem_cons_self
    obtain ⟨b,hb,hb',hb''⟩ := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    rw [List.length_cons,Nat.succ_mul,add_comm (L.length*m) m,pow_add]
    refine ⟨a*b,mul_pos ha hb,Nat.mul_le_mul ha' hb',?_⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hh
    · rw [Nat.cast_mul,mul_right_comm]
      exact ha''.mul (Sized.nat hb')
    rw [Nat.cast_mul,mul_assoc]
    exact (Sized.nat ha').mul (hb'' y hh)

private theorem fixed_field {x y z : ℂ} (hx : IsAlgebraic ℚ x) (hy : IsAlgebraic ℚ y) (hz : IsAlgebraic ℚ z) :
    ∃ (K : IntermediateField ℚ ℂ) (_ : NumberField K), x ∈ K ∧ y ∈ K ∧ z ∈ K := by
  let X := ℚ⟮x⟯
  let Y := ℚ⟮y⟯
  let Z := ℚ⟮z⟯
  have : FiniteDimensional ℚ X := adjoin.finiteDimensional hx.isIntegral
  have : FiniteDimensional ℚ Y := adjoin.finiteDimensional hy.isIntegral
  have : FiniteDimensional ℚ Z := adjoin.finiteDimensional hz.isIntegral
  let K := X ⊔ Y ⊔ Z
  have : NumberField K := NumberField.of_module_finite ℚ K
  exact ⟨K,inferInstance,(show X ≤ K from le_sup_left.trans le_sup_left) (mem_adjoin_simple_self ℚ x),
    (show Y ≤ K from le_sup_right.trans le_sup_left) (mem_adjoin_simple_self ℚ y),
    (show Z ≤ K from le_sup_right) (mem_adjoin_simple_self ℚ z)⟩

theorem fields (D : Curve) (u : D.Center) :
    ∀ᶠ b : ℕ in atTop, ∀ {α β : ℂ}, Bounded (D.w*α) b b → Bounded (D.w*β) b b →
      ∃ (K : IntermediateField ℚ ℂ) (_ : NumberField K) (T : Input K) (a : ℕ),
        Module.finrank ℚ K ≤ b^4 ∧ T.Cleared a (b^4) ∧ T.Realizes (algebraMap K ℂ) D u.z α β := by
  have hg : IsAlgebraic ℚ (-D.G/2) := by
    rw [div_eq_mul_inv]
    exact D.algebraic₂.neg.mul (show IsIntegral ℚ (2:ℂ) from (integralClosure ℚ ℂ).natCast_mem 2).isAlgebraic.inv
  obtain ⟨F,hF,hx,hy,hg⟩ := fixed_field u.hx_alg u.hy_alg hg
  letI := hF
  let x : F := ⟨_,hx⟩
  let y : F := ⟨_,hy⟩
  let z : F := ⟨_,hg⟩
  have hs (t : F) : ∀ᶠ b : ℕ in atTop, RatioLog.Scaled t b := by
    obtain ⟨m,hm⟩ := RatioLog.exists_scaled t
    exact (eventually_ge_atTop m).mono fun _ h => hm.mono h
  filter_upwards [hs x,hs y,hs z,eventually_ge_atTop (Module.finrank ℚ F),eventually_ge_atTop 10]
    with b hx hy hz hd hb α β hα hβ
  obtain ⟨E,hE,s,t,hs,ht,he,⟨p⟩⟩ := hα.join hβ
  letI := hE
  let K := F ⊔ E
  have : NumberField K := NumberField.of_module_finite ℚ K
  let f := (inclusion (show F ≤ K from le_sup_left)).toRingHom
  let g := (inclusion (show E ≤ K from le_sup_right)).toRingHom
  let T : Input K := ⟨⟨f x,f y,f z⟩,g s,g t⟩
  have hs' : RatioLog.Scaled s b := ⟨p.a,p.apos,p.a_le,p.first⟩
  have ht' : RatioLog.Scaled t b := ⟨p.b,p.bpos,p.b_le,p.second⟩
  let L := [f x,f y,f z,g s,g t]
  have hdata : ∀ v ∈ L, RatioLog.Scaled v b := by
    simp only [L,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,forall_const,and_true]
    exact ⟨hx.map f,hy.map f,hz.map f,hs'.map g,ht'.map g⟩
  obtain ⟨a,ha,hsmall,h⟩ := common_denominator L hdata
  change a ≤ 2^(5*b) at hsmall
  change ∀ x ∈ L, Sized ((a:K)*x) (5*b) at h
  have h₁ : 10*b ≤ b^4 := by
    refine le_trans (b:=b^2) (by nlinarith) (pow_le_pow_right₀ (by omega) (by decide))
  have hm : 5*b ≤ b^4 := by omega
  have hu (v : K) (hv : v ∈ L) := (h v hv).mono hm
  refine ⟨K,inferInstance,T,a,?_,?_,⟨rfl,rfl,rfl⟩,hs,ht⟩
  · calc
      _ ≤ Module.finrank ℚ F*Module.finrank ℚ E := finrank_sup_le ..
      _ ≤ b*(b*b) := Nat.mul_le_mul hd he
      _ = b^3 := by ring
      _ ≤ _ := pow_le_pow_right₀ (by omega) (by decide)
  refine ⟨ha,hsmall.trans (Nat.pow_le_pow_right (by decide) hm),
    ⟨hu _ (by simp [L,T]),hu _ (by simp [L,T]),?_⟩,hu _ (by simp [L,T]),hu _ (by simp [L,T])⟩
  rw [pow_two,mul_assoc]
  exact ((Sized.nat hsmall).mul (h (f z) (by simp [L]))).mono (by omega)

end
end ZilberPink.Schneider.ExpPeriod.Vector

/-!
# An auxiliary polynomial and its first nonzero slope coefficient

Arithmetic jet identities in a fixed common field provide a
single integral table for all slopes, at every higher order.
The conjugate product converts any nonzero coefficient into
a nonzero polynomial with integer coefficients.
-/

namespace ZilberPink.Schneider.ExpPeriod.Vector

open Polynomial RatioLog Precision Curve
open Curve.RayInput (denominator_pos denominator_cube_bound jetBudget jetBudget_le)
noncomputable section

namespace Input

variable {L H b : ℕ}

private theorem two_pow_bound (n : ℕ) : (2:ℝ)^n ≤ Real.exp n := by
  rw [show (n:ℝ) = (n:ℝ)*1 by ring,Real.exp_nat_mul]
  exact pow_le_pow_left₀ (by norm_num) (by linarith only [Real.add_one_le_exp 1]) n

private theorem total_cost {B h d : ℝ} (hb : 512 ≤ B) (hh : 0 ≤ h) (hd : d ≤ B) :
    h*B^2 + h*B + d*(2*h+3*h*B^2+h*B) ≤ B^4*h := by
  have hp : 0 ≤ B := by linarith
  have h₁ := mul_le_mul_of_nonneg_left (show 1 ≤ B^2 by nlinarith) hh
  have h₂ := mul_le_mul_of_nonneg_left (show B ≤ B^2 by nlinarith) hh
  calc
    _ ≤ 2*h*B^2 + B*(6*h*B^2) := by
      exact add_le_add (by linarith only [h₂])
        (mul_le_mul hd (by linarith only [h₁,h₂]) (by positivity) hp)
    _ = (2+6*B)*(h*B^2) := by ring
    _ ≤ B^2*(h*B^2) := mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
    _ = _ := by ring

variable {K : Type} [Field K] [NumberField K] {σ : K →+* ℂ}
    {D : Curve} {u α β : ℂ} {a : ℕ} {T : Input K}

/-- The cost is linear in the coefficient order. No upper bound
on that order is needed. -/
theorem Realizes.norm_jet (h : T.Realizes σ D u α β)
    (hu : u ∉ D.L.lattice) (ha : T.Cleared a b)
    (hb : 512 ≤ b) (hd : Module.finrank ℚ K ≤ b) (hH : L+1 ≤ H) (hn : L+2*H+6 ≤ 2^b)
    {c : Table L} (hc : ∀ i j k, |c i j k| ≤ 2^(H*b^2)) (hw : Real.posLog ‖D.w‖ ≤ (b:ℝ))
    (hp : T.poly c H ≠ 0) :
    ∃ q : Polynomial ℤ, q ≠ 0 ∧ LineApprox.size q ≤ (b:ℝ)^4 * H ∧
      ∀ s : ℂ, ‖s‖ ≤ (b:ℝ) → ‖(LineApprox.poly q).eval s‖ ≤
        ‖CauchyJet.coefficient (ray D c u α β s) H‖ * Real.exp ((b:ℝ)^4 * H) := by
  classical
  let d := RayInput.denominator a L H ^ 3
  have hpos : 0 < d := pow_pos (denominator_pos ha.pos L H) _
  have hj := jetBudget_le hb hH
  have hsize : 3*b+H*b^2+jetBudget L H b ≤ 3*H*b^2 := by
    have h₁ : 3*b ≤ H*b^2 :=
      (show 3*b ≤ b^2 by nlinarith).trans (le_mul_of_one_le_left (Nat.zero_le _) (by omega))
    rw [mul_assoc 3 H]
    omega
  let P := C (d:K) * T.poly c H
  have hP : P ≠ 0 := mul_ne_zero (C_ne_zero.mpr (Nat.cast_ne_zero.mpr hpos.ne')) hp
  have hdeg : P.natDegree ≤ H := (natDegree_C_mul_le _ _).trans (T.poly_degree c H)
  have hcoeff (i : ℕ) : Sized (P.coeff i) (3*H*b^2) := by
    unfold P
    rw [coeff_C_mul]
    exact (h.poly_bound hu ha hn hc le_rfl i).mono hsize
  have hbound (τ : K →+* ℂ) (i : ℕ) : ‖τ (P.coeff i)‖ ≤ Real.exp (3*(H:ℝ)*(b:ℝ)^2) := by
    simpa only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using
      ((hcoeff i).bound τ).trans (two_pow_bound _)
  obtain ⟨q,hq,he,_⟩ := LineApprox.exists_norm_polynomial hP (fun i => (hcoeff i).integral)
  have ht := total_cost (show (512:ℝ) ≤ b by exact_mod_cast hb) (Nat.cast_nonneg (α:=ℝ) H)
    (show (Module.finrank ℚ K:ℝ) ≤ b by exact_mod_cast hd)
  have hnon : 0 ≤ (H:ℝ)*(b:ℝ)^2 + H*b := by positivity
  refine ⟨q,hq,?_,fun s hs => ?_⟩
  · have hi := LineApprox.norm_polynomial_size hq he hdeg hbound
    have h' : 0 ≤ (Module.finrank ℚ K:ℝ) * ((H:ℝ)*b) := by positivity
    linarith only [ht,hi,h',hnon]
  have hlog : Real.posLog ‖s‖ ≤ (b:ℝ) := by
    apply max_le (Nat.cast_nonneg _)
    rcases eq_or_ne s 0 with rfl | h'
    · simp
    linarith only [hs,Real.log_le_sub_one_of_pos (norm_pos_iff.mpr h')]
  have hden : (d:ℝ) ≤ Real.exp ((H:ℝ)*(b:ℝ)^2) := by
    have h' : d ≤ 2^(H*b^2) := (denominator_cube_bound ha.small hn).trans
      (Nat.pow_le_pow_right (by decide) (by omega))
    have h'' : (d:ℝ) ≤ (2:ℝ)^(H*b^2) := by exact_mod_cast h'
    simpa only [Nat.cast_mul,Nat.cast_pow] using h''.trans (two_pow_bound _)
  have hw' : ‖D.w‖^H ≤ Real.exp ((H:ℝ)*(b:ℝ)) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (norm_nonneg _) ((Real.log_le_iff_le_exp (norm_pos_iff.mpr D.hw)).mp
      ((le_max_right ..).trans hw)) _
  let v₀ := ‖CauchyJet.coefficient (ray D c u α β s) H‖
  have hv₀ : 0 ≤ v₀ := norm_nonneg _
  have h₀ : ‖P.eval₂ σ s‖ ≤ v₀ * Real.exp ((H:ℝ)*(b:ℝ)^2 + H*b) := by
    unfold P
    rw [eval₂_mul,eval₂_C,map_natCast,h.poly_eval hu,norm_mul,Complex.norm_natCast,norm_mul,norm_pow,Real.exp_add]
    change (d:ℝ)*(‖D.w‖^H*v₀) ≤ _
    rw [←mul_assoc,mul_comm _ v₀]
    gcongr
  let R := (Module.finrank ℚ K:ℝ) * ((H:ℝ)+3*H*(b:ℝ)^2+H*Real.posLog ‖s‖)
  have hR : (H:ℝ)*(b:ℝ)^2 + H*b + R ≤ (b:ℝ)^4*H := by
    refine le_trans ?_ ht
    unfold R
    gcongr
    linarith only [Nat.cast_nonneg (α:=ℝ) H]
  calc
    _ ≤ ‖P.eval₂ σ s‖ * Real.exp R := LineApprox.norm_polynomial_eval he hdeg (by positivity) hbound σ s
    _ ≤ (v₀ * Real.exp ((H:ℝ)*(b:ℝ)^2+H*b)) * Real.exp R := mul_le_mul_of_nonneg_right h₀ (by positivity)
    _ ≤ _ := by rw [mul_assoc,←Real.exp_add]; exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hR) hv₀

end Input

open Filter CauchyJet

private theorem zero_of_poly {K : Type} [Field K] {T : Input K} {σ : K →+* ℂ} {D : Curve}
    {u α β : ℂ} (h : T.Realizes σ D u α β) (hu : u ∉ D.L.lattice)
    {L j : ℕ} {c : Table L} (hj : T.poly c j = 0) (s : ℂ) :
    coefficient (ray D c u α β s) j = 0 := by
  have he := h.poly_eval hu c s j
  rw [hj,eval₂_zero] at he
  exact (mul_eq_zero.mp he.symm).resolve_left (pow_ne_zero _ D.hw)

/-- A table vanishing simultaneously at all slopes. The norm
estimate applies at every admissible higher order without
replacing the table. -/
theorem norm_auxiliary (D : Curve) (u : D.Center) :
    ∀ᶠ b : ℕ in atTop, ∀ {α β : ℂ} {L J : ℕ},
      RatioLog.Bounded (D.w*α) b b → RatioLog.Bounded (D.w*β) b b →
      L+1 ≤ J → L+2*J+6 ≤ 2^b → 6*b^4*J^2 < (L+1)^3 →
      ∃ c : Table L, c ≠ 0 ∧ (∀ i j k, ‖(c i j k:ℂ)‖ ≤ Real.exp ((J:ℝ)*(b:ℝ)^8)) ∧
        (∀ s j, j < J → coefficient (ray D c u.z α β s) j = 0) ∧
        ∀ H, J ≤ H → L+2*H+6 ≤ 2^(b^4) → (∃ s, coefficient (ray D c u.z α β s) H ≠ 0) →
          ∃ q : Polynomial ℤ, q ≠ 0 ∧ LineApprox.size q ≤ (b:ℝ)^16 * H ∧
            ∀ s : ℂ, ‖s‖ ≤ (b:ℝ)^4 → ‖(LineApprox.poly q).eval s‖ ≤
              ‖coefficient (ray D c u.z α β s) H‖ * Real.exp ((b:ℝ)^16 * H) := by
  obtain ⟨A,hA⟩ := exists_nat_ge (Real.posLog ‖D.w‖)
  filter_upwards [fields D u,eventually_ge_atTop 512,eventually_ge_atTop A] with b hf hb hA' α β L J ha hd hl hn hr
  obtain ⟨K,hK,T,a,hdeg,hcost,hT⟩ := hf ha hd
  letI := hK
  let B := b^4
  have hm : b ≤ B := le_self_pow₀ (by omega) (by decide)
  have hB := hb.trans hm
  have hw := hA.trans (Nat.cast_le.mpr (hA'.trans hm))
  have hz : L+2*J+6 ≤ 2^B := hn.trans (Nat.pow_le_pow_right (by decide) hm)
  obtain ⟨c,hc,hc',hp⟩ := hT.exists_auxiliary u.regular hcost hz
    ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 6 hdeg)).trans_lt hr)
  have ht (i j k) : |c i j k| ≤ 2^(J*B^2) :=
    (hc' i j k).trans (pow_le_pow_right₀ (by norm_num) (jetBudget_le hB hl))
  refine ⟨c,hc,?_,fun s j hj => zero_of_poly hT u.regular (hp j hj) s,?_⟩
  · intro i j k
    have h : ‖(c i j k:ℂ)‖ ≤ (2:ℝ)^(J*B^2) := by
      rw [Complex.norm_intCast]
      exact_mod_cast ht i j k
    refine (h.trans (Input.two_pow_bound _)).trans_eq ?_
    rw [Nat.cast_mul,Nat.cast_pow,show (B:ℝ) = (b:ℝ)^4 by simp [B],←pow_mul]
  rintro H hJ hm ⟨s,hs⟩
  have hn : T.poly c H ≠ 0 := fun he => hs (zero_of_poly hT u.regular he s)
  have hc (i j k) : |c i j k| ≤ 2^(H*B^2) :=
    (ht i j k).trans (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right _ hJ))
  have he := hT.norm_jet u.regular hcost hB hdeg (hl.trans hJ) hm hc hw hn
  simpa only [Nat.cast_pow,←pow_mul,Nat.reduceMul] using he

end
end ZilberPink.Schneider.ExpPeriod.Vector
