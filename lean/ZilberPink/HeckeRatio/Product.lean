import ZilberPink.HeckeRatio.Truncation

/-!
# Clearing a polynomial in the discriminant multiplier

On a triangular sheet one factor in a product indexed by
divisors of the determinant has extra cancellation. Choosing
long enough polynomial parts absorbs any prescribed power of
the source invariant in that factor.
-/

namespace ZilberPink.Legendre.CM.DiscPart

open Filter Delta
open scoped Topology
noncomputable section

def multiplier (N : ℕ) (A : MatZ) (z : ℂ) := (N:ℂ)^12 * Node.slash A z

def den (k : ℕ) (x y : ℂ) := x^(k+1) * (poly k).eval y

def diff (k e : ℕ) (x y u : ℂ) := u * den k y x - (e:ℂ)^12 * den k x y

def obstruction (N k m : ℕ) (b x y u : ℂ) :=
  den k x y ^ N.divisors.card - b * (x^m * ∏ e ∈ N.divisors, diff k e x y u)

variable {N : ℕ} (hN : 0 < N) (A : Rep N)

private theorem term_congr {a : ℂ} {n : ℕ} {f g : ℂ → ℂ} (h : Term (Q N) n f a)
    (he : f =ᶠ[cusp] g) : Term (Q N) n g a :=
  Term.of_eq h.series h.limit (he.mono fun z hz => by simp only [cleared,hz])

private theorem node_disc {z : ℂ} (hz : 0 < z.im) : Node.disc z = Delta.disc z := by
  rw [Node.disc,Node.lift,UpperHalfPlane.ofComplex_apply_of_im_pos hz]
  rfl

include hN in
theorem multiplier_sheet {z : ℂ} (hz : 0 < z.im) :
    multiplier N A.mat z * Delta.disc z = (A.triple.1:ℂ)^12 * Delta.disc (frac A.mat z) := by
  have he : row A.mat z 1 = (A.triple.2.2:ℂ) := by
    simp [row,A.low,←(A.entries hN).2.2]
  have hd : (A.triple.2.2:ℂ) ≠ 0 := by
    exact_mod_cast (Nat.zero_lt_of_lt (A.triple_prop hN).2).ne'
  have hh : (N:ℂ) = (A.triple.1:ℂ)*A.triple.2.2 := by exact_mod_cast (A.triple_prop hN).1.symm
  rw [multiplier,Node.slash,node_disc hz,node_disc (frac_pos (A.det_pos hN) hz),he,hh,mul_pow]
  field_simp [Delta.disc_ne hz]

include hN in
theorem target_term : Term (Q N) (2*N)
    (fun z => multiplier N A.mat z * J (frac A.mat z)) (A.triple.1^12) := by
  have hh := pull (Node.idSheet hN) tendsto_id disc_J
  have hy := pull (Node.repSheet hN A) (rep_tendsto hN A) disc_J
  let H := fun z => J z * Delta.disc z
  have hu : Term (Q N) 0 (fun z => (H z)⁻¹) 1 := by
    have hi := hh.series.inv hh.limit one_ne_zero (by simp)
    have ht := hh.limit.inv₀ one_ne_zero
    rw [inv_one] at ht
    exact Term.of_eq hi ht (.of_forall (fun z => by simp [H,cleared]))
  have hc := Term.const (q:=Q N) (O.pow_mem (O.natCast_mem A.triple.1) 12)
  have ht := (((hc.mul (generator hN).leading).mul hy).mul hu)
  simp only [zero_add,add_zero,mul_one] at ht
  refine term_congr ht ?_
  filter_upwards [cusp_pos,hh.limit.eventually_ne one_ne_zero] with z hz hne
  have h : H z ≠ 0 := by simpa [cleared,H] using hne
  rw [←div_eq_mul_inv,div_eq_iff h]
  unfold H
  linear_combination -J z * J (frac A.mat z) * (multiplier_sheet hN A hz)

private theorem prod_terms {I : Type*} {n : ℕ} {f : I → ℂ → ℂ}
    (h : ∀ i, ∃ a, Term (Q N) n (f i) a) (s : Finset I) :
    ∃ a, Term (Q N) (n*s.card) (fun z => ∏ i ∈ s,f i z) a := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1,by simpa using (Term.const (q:=Q N) O.one_mem)⟩
  | insert i s hi ih =>
    obtain ⟨a,ha⟩ := h i
    obtain ⟨b,hb⟩ := ih
    refine ⟨a*b,?_⟩
    rw [Finset.card_insert_of_notMem hi,mul_add,mul_one,add_comm]
    simpa only [Finset.prod_insert hi] using ha.mul hb

include hN in
private theorem short {k m s : ℕ} (hk : 2*N*m < k) (hs : 0 < s) {a : ℂ}
    (hy : Term (Q N) s (fun z => J (frac A.mat z)) a) :
    Term (Q N) (2*N*(k+1)+s*k)
      (fun z => J z ^ m * diff k A.triple.1 (J z) (J (frac A.mat z)) (multiplier N A.mat z)) 0 := by
  let e := A.triple.1
  let p := 2*N
  let n := p*(k+1)+s*k
  have h₁ : p*m+(0+p*(k+1)+0) < n := by
    have h := Nat.le_mul_of_pos_left k hs
    unfold n p;omega
  have h₂ : p*m+(p+s*k+0) < n := by
    have h := Nat.le_mul_of_pos_left k (show 0 < 2*N by omega)
    unfold n p;rw [mul_add,mul_one];omega
  have hx := (generator hN).leading
  have hr := pull (Node.idSheet hN) tendsto_id (remainder_term k)
  have ht := pull (Node.repSheet hN A) (rep_tendsto hN A) (remainder_term k)
  have hc := Term.const (q:=Q N) (O.pow_mem (O.natCast_mem e) 12)
  have ha := ((hx.pow m).mul ((hc.mul (hx.pow (k+1))).mul ht)).raise (Q_limit hN) (Q_ne N) h₁
  have hb := ((hx.pow m).mul (((target_term hN A).mul (hy.pow k)).mul hr)).raise (Q_limit hN) (Q_ne N) h₂
  have hv := ha.sub hb
  rw [sub_self] at hv
  refine term_congr hv ?_
  filter_upwards [cusp_pos] with z hz
  simp only [id_eq,remainder,diff,den,e,pow_succ]
  linear_combination -J z^m * (J z^k * J z) * (J (frac A.mat z)^k * J (frac A.mat z)) *
    (multiplier_sheet hN A hz)

include hN in
theorem sheet_terms {k m s : ℕ} (hk : 2*N*m < k) (hs : 0 < s) {a : ℂ}
    (hy : Term (Q N) s (fun z => J (frac A.mat z)) a) :
    let n := 2*N*(k+1)+s*k
    Term (Q N) n (fun z => den k (J z) (J (frac A.mat z))) (a^k) ∧
      Term (Q N) (n*N.divisors.card) (fun z => J z^m *
        ∏ e ∈ N.divisors,diff k e (J z) (J (frac A.mat z)) (multiplier N A.mat z)) 0 := by
  let n := 2*N*(k+1)+s*k
  let D e z := diff k e (J z) (J (frac A.mat z)) (multiplier N A.mat z)
  have hx := (generator hN).leading
  have hd : Term (Q N) n (fun z => den k (J z) (J (frac A.mat z))) (a^k) := by
    simpa only [den,one_pow,one_mul] using (hx.pow (k+1)).mul (eval_term hN hs hy k)
  refine ⟨hd,?_⟩
  have hu := ((target_term hN A).mul (hy.pow k)).mul (eval_term hN (show 0 < 2*N by omega) hx k)
  rw [show 2*N+s*k+2*N*k = n by unfold n;ring] at hu
  have ht (e : ℕ) : ∃ c, Term (Q N) n (D e) c := by
    have hc := (Term.const (q:=Q N) (O.pow_mem (O.natCast_mem e) 12)).mul hd
    rw [zero_add] at hc
    refine ⟨_,term_congr (hu.sub hc) (.of_forall fun z => ?_)⟩
    simp only [D,diff,den,pow_succ',mul_assoc]
  let e := A.triple.1
  have he : e ∈ N.divisors := Nat.mem_divisors.mpr ⟨⟨_,(A.triple_prop hN).1.symm⟩,hN.ne'⟩
  obtain ⟨b,hb⟩ := prod_terms ht (N.divisors.erase e)
  have hh := (short hN A hk hs hy).mul hb
  change Term (Q N) (n+n*(N.divisors.erase e).card)
    (fun z => J z^m * D e z * ∏ i ∈ N.divisors.erase e,D i z) (0*b) at hh
  rw [zero_mul,add_comm n,←mul_add_one,Finset.card_erase_add_one he] at hh
  refine term_congr hh (.of_forall fun z => ?_)
  dsimp only
  rw [mul_assoc,Finset.mul_prod_erase N.divisors (fun i => D i z) he]

end
end ZilberPink.Legendre.CM.DiscPart

/-!
# Finite-place approximation of a Hecke multiplier

Let `X,Y` be the shifted source and target invariants, both
outside a valuation ring. For some divisor `e` of the determinant,
the ratio `U·Y/X` is close to `e^12·part k Y/part k X`.
One can prescribe the precision `k` and need not complete the field.
-/

namespace ZilberPink.Legendre.CM.DiscPart

open ModularValuation Delta
noncomputable section

variable {N : ℕ} (hN : 0 < N)

private def sheet (N k m : ℕ) (b : ℂ) (A : MatZ) (z : ℂ) :=
  obstruction N k m b (J z) (J (frac A z)) (multiplier N A z)

private theorem analytic_obstruction (N k m : ℕ) (b : ℂ) {f g h : ℂ → ℂ} {z : ℂ}
    (hf : AnalyticAt ℂ f z) (hg : AnalyticAt ℂ g z) (hh : AnalyticAt ℂ h z) :
    AnalyticAt ℂ (fun t => obstruction N k m b (f t) (g t) (h t)) z := by
  have ht (f g : ℂ → ℂ) (hf : AnalyticAt ℂ f z) (hg : AnalyticAt ℂ g z) :
      AnalyticAt ℂ (fun t => den k (f t) (g t)) z := by
    exact (hf.pow _).mul (hg.aeval_polynomial (poly k))
  have h₁ := ht _ _ hf hg
  have h₂ := ht _ _ hg hf
  apply (h₁.pow _).sub
  apply analyticAt_const.mul
  apply (hf.pow _).mul
  exact Finset.analyticAt_fun_prod _ (fun _ _ => (hh.mul h₂).sub (analyticAt_const.mul h₁))

include hN in
private theorem modular (k m : ℕ) (b c : ℂ) :
    Modular (fun z => c*∏ A : Rep N,sheet N k m b A.mat z) := by
  apply Node.modular_of_action
  · intro z hz
    refine analyticAt_const.mul (Finset.analyticAt_fun_prod _ fun A _ => ?_)
    have hp := A.det_pos hN
    exact analytic_obstruction _ _ _ _ (modular_J.analytic _ hz)
      ((modular_J.analytic _ (frac_pos hp hz)).comp (analytic_frac hp hz))
      (analyticAt_const.mul (Node.analytic_slash hp hz))
  intro g z hz
  have hg : 0 < (g:MatZ).det := by rw [g.property]; decide
  obtain ⟨e,he⟩ := Rep.exists_perm hN g
  rw [←Equiv.prod_comp e (fun A => sheet N k m b A.mat z)]
  refine congrArg (c*·) (Finset.prod_congr rfl fun A _ => ?_)
  obtain ⟨a,ha⟩ := he A
  rw [sheet,sheet,multiplier,multiplier,modular_J.frac g hz,←frac_mul _ hg hz,Node.slash_right _ g hz,
    ha,modular_J.frac_mul a ((e A).det_pos hN) hz,Node.slash_left a ((e A).det_pos hN) hz]

variable (V : ValuationSubring ℂ) {k m : ℕ} {b z : ℂ} {A : MatZ}

include hN in
private theorem normalized (hk : 2*N*m < k) (hb : b ∈ V) (A : Rep N) :
    Normalizable V N (sheet N k m b A.mat) := by
  let S := Node.repSheet hN A
  have hy := term_comp hN S.kp S.ne S.int S.inv S.upper S.nome
  obtain ⟨h₁,h₂⟩ := sheet_terms hN A hk (mul_pos (by decide) S.kp) hy
  have hs := (LocalTerm.of_term (V:=V) (h₁.pow N.divisors.card)).sub ((LocalTerm.of_term h₂).smul hb)
  rw [mul_zero,sub_zero] at hs
  apply normalizable V hs
  rw [V.mem_nonunits_iff_or,not_or,not_not]
  refine ⟨pow_ne_zero _ (pow_ne_zero _ (pow_ne_zero _ (inv_ne_zero S.ne))),?_⟩
  simp only [←inv_pow,inv_inv]
  exact integral_mem V (O.pow_mem (O.pow_mem (O.pow_mem S.int _) _) _)

include hN in
private theorem obstruction_ne (hk : 2*N*m < k) (hb : b ∈ V) (hA : A.det = N)
    (hz : 0 < z.im) (hx : J z ∉ V) : sheet N k m b A z ≠ 0 := by
  obtain ⟨n,c,hc⟩ := Normalizable.prod V (Finset.univ : Finset (Rep N)) fun B _ => normalized hN V hk hb B
  obtain ⟨B,g,hg⟩ := Rep.exists_of_det hN A hA
  intro he
  have hh : sheet N k m b B.mat z = 0 := by
    simpa only [sheet,multiplier,hg,modular_J.frac_mul g (B.det_pos hN) hz,Node.slash_left _ (B.det_pos hN) hz] using he
  apply hx
  apply hc.mem hN (modular hN k m b c) (by simp [V.mem_nonunits_iff_or,V.one_mem]) hz
  dsimp only
  rw [Finset.prod_eq_zero (Finset.mem_univ B) hh,mul_zero]

private theorem diff_eq {x y : ℂ} (hx : x ∉ V) (hy : y ∉ V) (k e : ℕ) (u : ℂ) :
    diff k e x y u = den k x y * (u*y/x*(part k x/part k y) - (e:ℂ)^12) := by
  have hu (u : ℂ) (h : u ∉ V) : (poly k).eval u = part k u * u^k :=
    (div_mul_cancel₀ _ (pow_ne_zero _ (pole_ne V h))).symm
  simp only [diff,den,hu _ hx,hu _ hy,pow_succ]
  field_simp [(part_unit V k hy).2.1,pole_ne V hx]

include hN in
private theorem long_part (hk : 2*N*(m*N.divisors.card) < k) (hA : A.det = N)
    (hz : 0 < z.im) (hx : J z ∉ V) (hy : J (frac A z) ∉ V) :
    let x := J z
    let y := J (frac A z)
    ∃ e ∈ N.divisors, x^m*(multiplier N A z*y/x*(part k x/part k y)-(e:ℂ)^12) ∈ V := by
  let x := J z
  let y := J (frac A z)
  let U := multiplier N A z
  let g (e : ℕ) := x^m*(U*y/x*(part k x/part k y)-(e:ℂ)^12)
  change ∃ e ∈ N.divisors, g e ∈ V
  by_contra! h
  let b := ∏ e ∈ N.divisors, (g e)⁻¹
  have hb : b ∈ V := V.toSubring.prod_mem (fun e he => V.nonunits_subset (inv_small V (h e he)))
  apply obstruction_ne hN V hk hb hA hz hx
  change den k x y ^ N.divisors.card - b * (x^(m*N.divisors.card) * ∏ e ∈ N.divisors, diff k e x y U) = 0
  rw [pow_mul,←Finset.prod_const,←Finset.prod_const,sub_eq_zero]
  unfold b
  rw [←Finset.prod_mul_distrib,←Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun e he => ?_
  rw [diff_eq V hx hy, mul_left_comm (x^m)]
  change _ = (g e)⁻¹ * (den k x y * g e)
  rw [mul_left_comm,inv_mul_cancel₀ (pole_ne V (h e he)),mul_one]

include hN in
/-- The precision is independent of the size and prime divisors
of the determinant. Either coordinate can be the larger pole. -/
theorem approximate (k : ℕ) (hA : A.det = N) (hz : 0 < z.im) (hx : J z ∉ V)
    (hy : J (frac A z) ∉ V) :
    let x := J z
    let y := J (frac A z)
    ∃ e ∈ N.divisors, ∀ s : ℂ, s/x ∈ V → s/y ∈ V →
      s^(k+1)*(multiplier N A z*y/x-(e:ℂ)^12*(part k y/part k x)) ∈ V := by
  let l := k+1+2*N*((k+1)*N.divisors.card)
  obtain ⟨e,he,h⟩ := long_part hN V (k:=l) (m:=k+1) (by unfold l;omega) hA hz hx hy
  refine ⟨e,he,fun s hs ht => ?_⟩
  have hu := V.toSubring.mul_mem (V.toSubring.pow_mem hs (k+1)) h
  rw [←mul_assoc,←mul_pow,div_mul_cancel₀ _ (pole_ne V hx)] at hu
  have h₁ := part_unit V l hx
  have h₂ := part_unit V l hy
  have hv := V.toSubring.mul_mem hu (V.toSubring.mul_mem h₂.1 h₁.2.2)
  have hw := V.toSubring.mul_mem (V.toSubring.pow_mem (natCast_mem V.toSubring e) 12)
    (ratio_close V (show k ≤ l by unfold l;omega) hx hy hs ht)
  convert V.toSubring.add_mem hv hw using 1
  field_simp [h₁.2.1,h₂.2.1,(part_unit V k hx).2.1,pole_ne V hx];ring

end
end ZilberPink.Legendre.CM.DiscPart
