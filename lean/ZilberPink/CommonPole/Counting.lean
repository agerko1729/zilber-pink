import ZilberPink.CommonPole.Determinant
import ZilberPink.CommonPole.Disks
import ZilberPink.CommonPole.Radii

/-! Degree and error budgets for the incidence determinant. -/

namespace ZilberPink.IncidenceCount

open Metric
noncomputable section

/-- The two equations save two powers of the polynomial degree.
Taylor approximation consumes one of the two. -/
theorem choose_degree (p h b k : ℕ) :
    ∃ L : ℕ, 0 < L ∧ ∀ d ≤ h, ∃ T : ℕ,
      2*(T*(4*(k*(h*L))+1)) ≤ (L+1)^d ∧
      ((p+2)*L+1)^p*(2^h*(b+1)^h*(h*L+2*L+1)^d) < (T+1)*(L+1)^(p+2) := by
  let A := 2^h*(b+1)^h*(h+3)^h
  let K := 4*k*h+1
  let P := (p+3)^p
  let L := 2*P*K*A+1
  refine ⟨L,by unfold L;omega,fun d hd => ?_⟩
  let n := 4*(k*(h*L))+1
  let m := (L+1)^d
  let T := m/(2*n)
  have hn : 0 < n := by unfold n;omega
  have hh : (h*L+2*L+1)^d ≤ (h+3)^h*m := by
    calc
      _ ≤ ((h+3)*(L+1))^d := Nat.pow_le_pow_left (by nlinarith) _
      _ = (h+3)^d*m := mul_pow ..
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) hd)
  refine ⟨T,?_,?_⟩
  · change 2*(T*n) ≤ m
    rw [mul_left_comm]
    exact Nat.div_mul_le_self ..
  have hu : m ≤ (T+1)*(2*n) :=
    ((Nat.div_lt_iff_lt_mul (by omega : 0 < 2*n)).mp (Nat.lt_succ_self _)).le
  have hkn : n ≤ K*(L+1) := by
    change 4*(k*(h*L))+1 ≤ (4*k*h+1)*(L+1)
    nlinarith [Nat.zero_le (k*h)]
  have hs : ((p+2)*L+1)^p ≤ P*(L+1)^p := by
    unfold P
    rw [←mul_pow]
    apply Nat.pow_le_pow_left
    nlinarith
  calc
    _ ≤ (P*(L+1)^p)*(2^h*(b+1)^h*((h+3)^h*m)) := by gcongr
    _ = P*(L+1)^p*A*m := by unfold A;ring
    _ ≤ P*(L+1)^p*A*((T+1)*(2*(K*(L+1)))) := by
      gcongr
      exact hu.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hkn))
    _ = (T+1)*(L+1)^p*(L+1)*(2*P*K*A) := by ring
    _ < (T+1)*(L+1)^p*(L+1)*(L+1) := Nat.mul_lt_mul_of_pos_left (by unfold L;omega) (by positivity)
    _ = _ := by rw [pow_add];ring

private theorem error_bound (m n : ℕ) {A H : ℝ} (hA : 0 ≤ A) (hH : 2 ≤ H)
    (hbig : 64*((m:ℝ)+1)^2*A < H) :
    let X := H^n
    let δ := A*X*(H⁻¹)^(4*n+1)
    0 ≤ δ ∧ δ ≤ 1 ∧ (4*((m:ℝ)+1)*(X+1))^2*δ < 1 := by
  let X := H^n
  let δ := A*X*(H⁻¹)^(4*n+1)
  have hX : 1 ≤ X := one_le_pow₀ (by linarith)
  have hδ : 0 ≤ δ := by unfold δ;positivity
  have hd : δ = A/(X^3*H) := by
    unfold δ X
    rw [inv_pow,pow_add,pow_one,mul_comm 4 n,pow_mul]
    field_simp
  have ht : (4*((m:ℝ)+1)*(X+1))^2*δ < 1 := by
    calc
      _ ≤ (4*((m:ℝ)+1)*(2*X))^2*δ := by gcongr;linarith
      _ = 64*((m:ℝ)+1)^2*A/(X*H) := by rw [hd];field_simp;ring
      _ < 1 := (div_lt_one (by positivity)).mpr (hbig.trans_le (le_mul_of_one_le_left (by positivity) hX))
  have h₀ : 1 ≤ (4*((m:ℝ)+1)*(X+1))^2 := one_le_pow₀ (by nlinarith [Nat.cast_nonneg (α:=ℝ) m])
  exact ⟨hδ,((le_mul_of_one_le_left hδ h₀).trans_lt ht).le,ht⟩

theorem Reduces.dependent {I U : Type} [Fintype I] [Fintype U] [DecidableEq U]
    {z : I → ℂ} {Y : U → I → ℤ} {w : ℂ} {r C H : ℝ} {n T : ℕ}
    (h : Reduces z (fun j i => (Y j i:ℂ)) w r C T)
    (hC : 1 ≤ C) (hr : 0 < r) (hH : 2 ≤ H) (hm : 0 < Fintype.card U)
    (ht : 2*(T*(4*n+1)) ≤ Fintype.card U)
    (hbig : 64*((Fintype.card U:ℝ)+1)^2*(2*Fintype.card U*eliminationBound (Fintype.card U) C) < H)
    (hz : ∀ i, dist (z i) w ≤ r/H) (hv : ∀ j i, ‖(Y j i:ℂ)‖ ≤ H^n) :
    ¬LinearIndependent ℂ (fun j i => (Y j i:ℂ)) := by
  classical
  obtain ⟨V,hV,he⟩ := h.approximate hC hr hH hz hv (4*n+1)
  obtain ⟨hd,hd',hs⟩ := error_bound (Fintype.card U) n (by unfold eliminationBound; positivity) hH hbig
  rw [Matrix.rank_eq_finrank_span_cols] at hV
  exact dependent_of_approx Y V.col hm (one_le_pow₀ (by linarith)) hd hd' hv he hV ht hs

theorem Eliminate.reduces {I U : Type} [DecidableEq U] {z : I → ℂ} {Y : U → I → ℂ}
    {w : ℂ} {r C : ℝ} {T : ℕ}
    (h : ∀ s : Finset U, T < s.card → Eliminate z Y s w r C)
    (E : Finset I) (hz : ∀ i ∈ E, dist (z i) w ≤ r) :
    Reduces (fun i : E => z i.val) (fun j i => Y j i.val) w r C T := by
  intro s hs
  obtain ⟨j,hj,g,hg,hb,hv⟩ := h s hs
  exact ⟨j,hj,g,fun l _ t ht => ⟨hg l t ht,hb l t ht⟩, fun i => hv i.val (hz i.val i.property)⟩

end
end ZilberPink.IncidenceCount

/-! A disk of many samples acquires a new polynomial relation. -/

namespace ZilberPink.IncidenceCount

open Metric
noncomputable section

variable {I : Type} {h : ℕ}
def sample (w : I → Fin h → ℤ) (E : Finset I) : E → Fin h → ℂ :=
  fun t i => (w t.val i:ℂ)

theorem Dependent.restrict {w : I → Fin h → ℤ} {E F : Finset I} {J : Finset (Fin h)} {b c : ℕ}
    (hr : Dependent (sample w E) b J) (hs : F ⊆ E) (hb : b ≤ c) : Dependent (sample w F) c J := by
  obtain ⟨P,hP,hd,hv,he⟩ := hr
  exact ⟨P,hP,hd.trans hb,hv,fun t => he ⟨t.val,hs t.property⟩⟩

/-- Chart constants are chosen after the degree L has been fixed. -/
theorem advance (p b k : ℕ) (J : Finset (Fin h)) :
    ∃ L : ℕ, ∀ (M : ℕ) (C : ℝ), ∃ B : ℝ, ∀ H : ℝ, B ≤ H →
      ∀ (src : Fin 2 → Fin p) (l : Slots h) (x : ℂ → Fin (p+2) → ℂ) (z : I → ℂ) (w : I → Fin h → ℤ) (E : Finset I),
      Chart x L 0 3 M C → E.Nonempty → (∀ i ∈ E, ‖z i‖ ≤ 1) →
      (∀ i ∈ E, ∀ j, ‖(w i j:ℂ)‖ ≤ H^k) →
      (∀ i ∈ E, Incidence src l (fun j => (w i j:ℂ)) (x (z i))) →
      (∀ K : Finset (Fin h), J.card < K.card → Dependent (sample w E) b K) →
      Sparse E z H (H^8) →
      ∃ F ⊆ E, (E.card:ℝ) ≤ H^15*F.card ∧ Dependent (sample w F) (h*L) J := by
  classical
  obtain ⟨L,hL,ht⟩ := choose_degree p h b k
  obtain ⟨T,ht,hc⟩ := ht J.card (by simpa using Finset.card_le_univ J)
  let U := Column J L
  let m := Fintype.card U
  have hm : m = (L+1)^J.card := column_card ..
  rw [←hm] at ht
  refine ⟨L,fun M C => ?_⟩
  let A := 64*((m:ℝ)+1)^2*(2*m*eliminationBound m (C^2))
  let Q := 2^m*(m*M)
  refine ⟨max (max 10000 (A+1)) (2*(1+(Q:ℝ))),?_⟩
  intro H hH src l x z w E hchart hE hz hw hi hrel hsp
  have hlarge : 10000 ≤ H := (le_max_left ..).trans ((le_max_left ..).trans hH)
  have hbg : A < H := (lt_add_one _).trans_le ((le_max_right ..).trans ((le_max_left ..).trans hH))
  have h₁ : 1 ≤ H := by linarith
  have hV := space_bound (sample w E) (h*L+2*L) hrel
  obtain ⟨S,hS,hel⟩ := hchart.eliminate (fun i : E => z i.val) src l (sample w E)
    (fun i => hi i.val i.property) (column : U → _) (h*L) T column_degree
    ((Nat.mul_le_mul_left _ hV).trans_lt hc)
  have hK : 2*(1+(S.card:ℝ)) ≤ H := le_trans (by gcongr) ((le_max_right ..).trans hH)
  obtain ⟨F,hF,t,r,hr,hsub,hfar,hnear,hsize⟩ := hsp.select hE hz (one_le_pow₀ h₁) S hK
  have hcost : 4802*(1+H^8)*H^3 ≤ H^15 := by
    calc
      _ ≤ 4802*(2*H^8)*H^3 := by gcongr;linarith [one_le_pow₀ (n:=8) h₁]
      _ = 9604*H^11 := by ring
      _ ≤ H^4*H^11 := by gcongr;exact (by linarith : 9604 ≤ H).trans (le_self_pow₀ h₁ (by norm_num))
      _ = _ := by ring
  refine ⟨F,hF,hsize.trans (mul_le_mul_of_nonneg_right hcost (by positivity)),?_⟩
  let v (i : F) := w i.val
  have hu : Reduces (fun i : F => z i.val) (fun j : U => fun i => (values v j i:ℂ)) t r (C^2) T := by
    intro s hs
    obtain ⟨j,hj,g,hg,hb,he⟩ := hel t r hr hsub hfar s hs
    refine ⟨j,hj,g,fun n _ u hu => ⟨hg n u hu,hb n u hu⟩,fun i => ?_⟩
    have hh := he ⟨i.val,hF i.property⟩
      ((hnear i.val i.property).trans (div_le_self hr.le h₁))
    change MvPolynomial.eval (fun n => (v i n:ℂ)) (column j) =
      ∑ u ∈ s.erase j, g u (z i.val)*MvPolynomial.eval (fun n => (v i n:ℂ)) (column u) at hh
    simpa only [eval_column] using hh
  apply dependent_of_values v
  apply hu.dependent (one_le_pow₀ hchart.one_le) hr (by linarith) (by change 0 < m;rw [hm];positivity)
    ht hbg (fun i => hnear i.val i.property)
  intro j i
  rw [pow_mul]
  exact values_bound v (one_le_pow₀ h₁) (fun i => hw i.val (hF i.property)) j i

end
end ZilberPink.IncidenceCount

/-!
# A power saving on a chart

For each subset of the entries in a pair of matching matrices we
obtain one nonzero relation, starting from the largest subsets.
Shrinking the sample preserves all earlier relations.
-/

namespace ZilberPink.IncidenceCount

noncomputable section
variable {p h : ℕ}

structure Population (n k h : ℕ) (H : ℝ) (s : ℂ) (src : Fin 2 → Fin p) (l : Slots h) (x : ℂ → Fin (p+2) → ℂ)
    (z : ℂ → ℂ) (w : ℂ → Fin h → ℤ) (E : Finset ℂ) : Prop where
  integral : IsIntegral ℤ s
  degree : ((minpoly ℚ s).natDegree:ℝ) = H^n
  house : ∀ σ : ℂ ≃+* ℂ, ‖σ s‖ ≤ H^k
  orbit : ∀ i ∈ E, ∃ σ : ℂ ≃+* ℂ, σ s = i
  size : ((minpoly ℚ s).natDegree:ℝ) ≤ H*E.card
  parameter : ∀ i ∈ E, ‖z i‖ ≤ 1
  compare : ∀ i ∈ E, ∀ j ∈ E, ‖i-j‖ ≤ H^k*‖z i-z j‖
  entries : ∀ i ∈ E, ∀ j, ‖(w i j:ℂ)‖ ≤ H^k
  matching : ∀ i ∈ E, Incidence src l (fun j => (w i j:ℂ)) (x (z i))

variable {n k : ℕ} {H : ℝ} {s : ℂ} {src : Fin 2 → Fin p} {l : Slots h} {x : ℂ → Fin (p+2) → ℂ}
    {z : ℂ → ℂ} {w : ℂ → Fin h → ℤ} {E F : Finset ℂ}

private theorem Population.nonempty (hp : Population n k h H s src l x z w E) (hH : 1 ≤ H) :
    E.Nonempty := by
  have hv := hp.size
  rw [hp.degree] at hv
  have hh : 0 < (E.card:ℝ) := pos_of_mul_pos_right ((by positivity : 0 < H^n).trans_le hv) (by positivity)
  exact Finset.card_pos.mp (Nat.cast_pos.mp hh)

private theorem Population.restrict (hp : Population (16*n) k h H s src l x z w E) (hH : 1 ≤ H)
    (hF : F ⊆ E) (he : (E.card:ℝ) ≤ H^15*F.card) : Population n k h (H^16) s src l x z w F := by
  have hk : H^k ≤ (H^16)^k := pow_le_pow_left₀ (by positivity) (le_self_pow₀ hH (by norm_num)) _
  refine ⟨hp.integral,by rw [hp.degree,pow_mul],fun σ => (hp.house σ).trans hk,
    fun i hi => hp.orbit i (hF hi),?_,fun i hi => hp.parameter i (hF hi),
    fun i hi j hj => (hp.compare i (hF hi) j (hF hj)).trans (mul_le_mul_of_nonneg_right hk (norm_nonneg _)),
    fun i hi j => (hp.entries i (hF hi) j).trans hk,fun i hi => hp.matching i (hF hi)⟩
  calc
    _ ≤ H*E.card := hp.size
    _ ≤ H*(H^15*F.card) := mul_le_mul_of_nonneg_left he (by positivity)
    _ = _ := by ring

private theorem empty_independent (hE : E.Nonempty) (b : ℕ) :
    ¬ Dependent (sample w E) b ∅ := by
  rintro ⟨P,hP,_,ha,hv⟩
  obtain ⟨i,hi⟩ := hE
  have he := MvPolynomial.vars_eq_empty_iff_eq_C.mp (Finset.subset_empty.mp ha)
  have hu := hv ⟨i,hi⟩
  rw [he,MvPolynomial.eval_C] at hu
  exact hP (he.trans (by rw [hu,map_zero]))

def levels (q : ℕ) : ℕ := 16^(q+1)

private theorem eliminate_all (k : ℕ) (A : Finset (Finset (Fin h))) (b : ℕ) :
    ∃ Λ : Finset ℕ, ∀ (M : ℕ) (C : ℝ), ∃ B : ℝ, ∀ {H : ℝ}, B ≤ H →
      ∀ {s : ℂ} {src : Fin 2 → Fin p} {l x z w E}, Population (levels A.card) k h H s src l x z w E →
      (∀ L ∈ Λ, Chart x L 0 3 M C) →
      (∀ J, J ∉ A → Dependent (sample w E) b J) → False := by
  classical
  induction A using Finset.strongInduction generalizing b with
  | H A ih =>
    rcases A.eq_empty_or_nonempty with he|he
    · refine ⟨∅,fun _ _ => ⟨1,?_⟩⟩
      intro H hH s src l x z w E hp _ hd
      exact empty_independent (hp.nonempty hH) b (hd ∅ (by simp [he]))
    obtain ⟨J,hJ,hmax⟩ := A.exists_max_image (fun J => J.card) he
    obtain ⟨L,hL⟩ := advance (I:=ℂ) p b k J
    let b' := max b (h*L)
    obtain ⟨Λ,hΛ⟩ := ih (A.erase J) (Finset.erase_ssubset hJ) b'
    have hn : levels A.card = 16*levels (A.erase J).card := by
      unfold levels
      rw [←Finset.card_erase_add_one hJ,pow_succ']
    have hn' : 8 ≤ levels A.card := by
      unfold levels
      exact (by decide : 8 ≤ 16).trans (Nat.le_self_pow (by omega) _)
    obtain ⟨R,hR⟩ := sparse_conjugates (levels A.card) k hn'
    refine ⟨insert L Λ,fun M C => ?_⟩
    obtain ⟨B,hB⟩ := hL M C
    obtain ⟨D,hD⟩ := hΛ M C
    refine ⟨max (max 1 R) (max B D),?_⟩
    intro H hh s src l x z w E hp hc hd
    simp only [max_le_iff] at hh
    have hsp := hR H hh.1.2 s hp.integral hp.house hp.degree E hp.orbit hp.size z hp.compare
    obtain ⟨F,hF,hs,hj⟩ := hB H hh.2.1 src l x z w E (hc L (Finset.mem_insert_self ..))
      (hp.nonempty hh.1.1) hp.parameter hp.entries hp.matching
      (fun K hK => hd K (fun ht => hK.not_ge (hmax K ht))) hsp
    rw [hn] at hp
    apply hD (hh.2.2.trans (le_self_pow₀ hh.1.1 (by norm_num))) (hp.restrict hh.1.1 hF hs)
      (fun m hm => hc m (Finset.mem_insert_of_mem hm))
    intro K hK
    by_cases h' : K = J
    · subst K
      exact hj.restrict (Finset.Subset.refl _) (le_max_right ..)
    exact (hd K (fun ht => hK (Finset.mem_erase.mpr ⟨h',ht⟩))).restrict hF (le_max_left ..)

/-- On the listed finite collection of analytic tests, a parameter
disk cannot contain at least D/H conjugates, where D=H^n. -/
theorem power_saving (p h k : ℕ) :
    ∃ Λ : Finset ℕ, ∀ (M : ℕ) (C : ℝ), ∃ B : ℝ, ∀ {H : ℝ}, B ≤ H →
      ∀ {s : ℂ} {src : Fin 2 → Fin p} {l x z w E}, Population (levels (2^h)) k h H s src l x z w E →
      (∀ L ∈ Λ, Chart x L 0 3 M C) → False := by
  classical
  obtain ⟨Λ,hΛ⟩ := eliminate_all (p:=p) (h:=h) k Finset.univ 0
  refine ⟨Λ,fun M C => ?_⟩
  obtain ⟨B,hB⟩ := hΛ M C
  simp only [Finset.card_univ,Fintype.card_finset,Fintype.card_fin] at hB
  refine ⟨B,?_⟩
  intro H hh s src l x z w E hp hc
  exact hB hh hp hc (by simp)

end
end ZilberPink.IncidenceCount
