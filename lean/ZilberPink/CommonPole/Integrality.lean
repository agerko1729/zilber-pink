import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import ZilberPink.CommonPole.Denominators

/-!
# Two modular correspondences sharing a source

Scale the smaller determinant to the larger by a square factor.
Only the larger correspondence needs to be primitive.
-/

namespace ZilberPink.Legendre.ModularValuation

open CM Delta
noncomputable section

variable {N M k : ℕ} {x y z a b : ℂ}

def pairFactor (a b : ℂ) (A B : Rep N) (w : ℂ) : ℂ :=
  a*(J w-J (frac A.mat w)) - b*(J w-J (frac B.mat w))

theorem modular_pair_product (hN : 0 < N) (a b c : ℂ) :
    Modular (fun w => c * ∏ t ∈ (primitiveReps N).product (Finset.univ : Finset (Rep N)),
      pairFactor a b t.1 t.2 w) := by
  apply modular_of_action
  · intro w hw
    refine analyticAt_const.mul (Finset.analyticAt_fun_prod _ fun t _ => ?_)
    have ht (A : Rep N) := (modular_J.analytic w hw).sub
      ((modular_J.analytic _ (frac_pos (A.det_pos hN) hw)).comp (analytic_frac (A.det_pos hN) hw))
    exact (analyticAt_const.mul (ht t.1)).sub (analyticAt_const.mul (ht t.2))
  intro g w
  obtain ⟨e,he,hJ⟩ := primitive_action hN g w
  refine congrArg (c * ·) (Finset.prod_equiv (e.prodCongr e) ?_ ?_)
  · rintro ⟨A,B⟩
    simpa using he A
  rintro ⟨A,B⟩ _
  simp only [pairFactor,modular_J.action,hJ]
  rfl

theorem pair_product_zero (hN : 0 < N) (hy : Correspondence N x y)
    (hm : ∀ L : ℕ, 0 < L → Correspondence L x y → N ≤ L) (hz : Correspondence M x z)
    (hk : N = k^2*M) (he : a*(x-y) = b*(x-z)) :
    ∃ w : ℂ, 0 < w.im ∧ J w+768=x ∧
      (∏ t ∈ (primitiveReps N).product (Finset.univ : Finset (Rep N)), pairFactor a b t.1 t.2 w) = 0 := by
  obtain ⟨w,hw,hx,A,hA,ha⟩ := exists_primitive hN hy hm
  obtain ⟨u,hu,hx',B,hB,hb⟩ := hz
  obtain ⟨g,hg⟩ := (J_eq_iff hu hw).mp (add_right_cancel (hx'.trans hx.symm))
  let D := (k:ℤ) • (B * (g:MatZ))
  have hd : D.det = N := by
    unfold D
    rw [Matrix.det_smul,Fintype.card_fin,Matrix.det_mul,hB,g.property,mul_one,hk,Nat.cast_mul,Nat.cast_pow]
  have hf : frac D w = frac B u := by
    have h₀ : k ≠ 0 := by rintro rfl; simp at hk; omega
    unfold D
    rw [frac_scale _ h₀,CM.frac_mul _ (g.property.symm ▸ zero_lt_one) hw,hg]
  obtain ⟨C,s,hs⟩ := Rep.exists_of_det hN D hd
  rw [←hf,hs,modular_J.frac_mul s (C.det_pos hN) hw] at hb
  refine ⟨w,hw,hx,Finset.prod_eq_zero (i:=(A,C)) (Finset.mem_product.mpr ⟨hA,Finset.mem_univ C⟩) ?_⟩
  rw [←hx,←ha,←hb] at he
  simpa [pairFactor] using sub_eq_zero.mpr he

end
end ZilberPink.Legendre.ModularValuation

/-! First and second differences of roots of unity modulo the residue prime. -/

namespace ZilberPink.Legendre.ModularValuation

open CM
noncomputable section

variable (V : ValuationSubring ℂ) {p e : ℕ} (hp : p.Prime) (hm : (p:ℂ) ∈ V.nonunits)

private theorem residue_zero (x : V) :
    IsLocalRing.residue V x = 0 ↔ (x:ℂ) ∈ V.nonunits := by
  rw [IsLocalRing.residue_eq_zero_iff,V.coe_mem_nonunits_iff]

include hp hm in
private theorem residue_char : CharP (IsLocalRing.ResidueField V) p := by
  apply (CharP.charP_iff_prime_eq_zero hp).mpr
  rw [←map_natCast (IsLocalRing.residue V),residue_zero]
  simpa using hm

include hp hm in
theorem int_small (a : ℤ) : (a:ℂ) ∈ V.nonunits ↔ (p:ℤ) ∣ a := by
  haveI := residue_char V hp hm
  have he := residue_zero V (a:V)
  simpa [CharP.intCast_eq_zero_iff (IsLocalRing.ResidueField V) p] using he.symm

include hp hm in
theorem reduction_one {x : ℂ} (hx : x^(p^e) = 1) : 1-x ∈ V.nonunits := by
  haveI := residue_char V hp hm
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : IsIntegrallyClosedIn V.toSubring ℂ := inferInstanceAs (IsIntegrallyClosedIn V ℂ)
  let t : V := ⟨x,mem_of_integral V.toSubring (root_integral (pow_pos hp.pos _) hx)⟩
  have he : t^(p^e) = 1 := Subtype.ext hx
  have hh := congrArg (IsLocalRing.residue V) he
  rw [map_pow,map_one] at hh
  have h : (1-IsLocalRing.residue V t)^(p^e) = 0 := by rw [sub_pow_char_pow,one_pow,hh,sub_self]
  apply (residue_zero V (1-t)).mp
  rw [map_sub,map_one]
  exact eq_zero_of_pow_eq_zero h

private theorem step_sum {x : ℂ} (h : 1-x ∈ V.nonunits) (m : ℕ) :
    ∃ c ∈ V, (1-x^m) = (1-x)*((m:ℂ)+(x-1)*c) ∧
      2*c-(m:ℂ)*((m:ℂ)-1) ∈ V.nonunits := by
  have hx : x ∈ V := by simpa using V.toSubring.sub_mem V.one_mem (V.nonunits_subset h)
  induction m with
  | zero => exact ⟨0,V.zero_mem,by simp,by simp⟩
  | succ m ih =>
    obtain ⟨c,hc,he,hb⟩ := ih
    refine ⟨m+x*c,V.toSubring.add_mem (natCast_mem _ _) (V.toSubring.mul_mem hx hc),?_,?_⟩
    · rw [Nat.cast_succ,pow_succ]
      linear_combination x*he
    rw [Nat.cast_succ,show 2*(m+x*c)-((m:ℂ)+1)*(m+1-1) =
      (2*c-m*(m-1))- (2*c)*(1-x) by ring]
    exact V.nonunits.sub_mem hb (mul_nonunit V (V.toSubring.mul_mem (natCast_mem _ 2) hc) h)

private theorem inv_of_unit {x : ℂ} (h : x ∉ V.nonunits) : x ≠ 0 ∧ x⁻¹ ∈ V := by
  rwa [V.mem_nonunits_iff_or,not_or,not_not] at h

include hp hm in
/-- With three distinct residues 0,a,b, cancellation of the linear
coefficient in the phase forces the quadratic coefficient to be a unit. -/
theorem phase_linear {α : ℂ} (hα : IsPrimitiveRoot α (p^e)) (he : 0 < e)
    (a b : ℤ) (ha : (a:ℂ) ∉ V.nonunits) (hab : (a:ℂ)-(b:ℂ) ∉ V.nonunits) (m : ℕ) :
    ∃ H ∈ V, 1-α^m = (1-α)*H ∧ (a:ℂ)-b*H ≠ 0 ∧ (1-α)/((a:ℂ)-b*H) ∈ V := by
  have h₁ := one_lt_pow₀ hp.one_lt he.ne'
  have hd : 1-α ≠ 0 := sub_ne_zero.mpr (hα.ne_one h₁).symm
  have ht := reduction_one V hp hm hα.pow_eq_one
  have hi := V.nonunits_subset ht
  by_cases htwo : p^e = 2
  · have hf : (α^m)^2 = 1 := by rw [pow_right_comm,←htwo,hα.pow_eq_one,one_pow]
    by_cases hh : α^m = 1
    · obtain ⟨ha₀,ha'⟩ := inv_of_unit V ha
      refine ⟨0,V.zero_mem,by simp [hh],by simpa only [mul_zero,sub_zero] using ha₀,?_⟩
      simpa [div_eq_mul_inv] using V.toSubring.mul_mem hi ha'
    have hh' : α^m = α := by
      have hg : α^2 = 1 := by rw [←htwo,hα.pow_eq_one]
      have u := (sq_eq_one_iff.mp hf).resolve_left hh
      have v := (sq_eq_one_iff.mp hg).resolve_left (hα.ne_one h₁)
      exact u.trans v.symm
    obtain ⟨ha₀,ha'⟩ := inv_of_unit V hab
    refine ⟨1,V.one_mem,by simp [hh'],by simpa,?_⟩
    simpa [div_eq_mul_inv] using V.toSubring.mul_mem hi ha'
  have hφ : 2 ≤ (p^e).totient := by
    have hv := Nat.totient_pos.mpr (zero_lt_one.trans h₁)
    have hl := Nat.totient_eq_one_iff (n:=p^e)
    omega
  haveI : IsIntegrallyClosedIn V.toSubring ℂ := inferInstanceAs (IsIntegrallyClosedIn V ℂ)
  have hpf : (p:ℂ)/(1-α) ∈ V.nonunits := by
    have hh := mem_of_integral V.toSubring (integral_primePower_quotient hp he hα)
    have hu := mul_nonunit V (V.toSubring.mul_mem hh (V.toSubring.pow_mem hi ((p^e).totient-2))) ht
    convert hu using 1
    rw [show (1-α)^(p^e).totient = (1-α)^((p^e).totient-2)*(1-α)^2 from
      (congrArg (fun i => (1-α)^i) (Nat.sub_add_cancel hφ).symm).trans (pow_add ..)]
    field_simp
  obtain ⟨c,hc,hh,hc'⟩ := step_sum V ht m
  let H := (m:ℂ)+(α-1)*c
  have hb : (b:ℂ) ∈ V := intCast_mem _ _
  have hH : H ∈ V := by
    rw [show H = m - (1-α)*c by unfold H;ring]
    exact V.toSubring.sub_mem (natCast_mem _ _) (V.toSubring.mul_mem hi hc)
  have hn : ((a:ℂ)-b*H)/(1-α) ∉ V.nonunits := by
    intro hs
    have hj : (a:ℂ)-b*m ∈ V.nonunits := by
      convert V.nonunits.sub_mem (mul_nonunit V hi hs) (mul_nonunit V (V.toSubring.mul_mem hb hc) ht) using 1
      unfold H;field_simp;ring
    obtain ⟨r,hr⟩ := (int_small V hp hm (a-b*m)).mp (by simpa using hj)
    have hr' : (a:ℂ)-b*m = (p:ℂ)*r := by exact_mod_cast hr
    have hz : (b:ℂ)*c ∈ V.nonunits := by
      have hv := mul_nonunit V (intCast_mem V.toSubring r) hpf
      convert V.nonunits.sub_mem hs hv using 1
      unfold H;field_simp;linear_combination -hr'
    have hv : (b:ℂ)*m*(m-1) ∈ V.nonunits := by
      convert V.nonunits.sub_mem (V.nonunits.add_mem hz hz) (mul_nonunit V hb hc') using 1
      ring
    have hq : (a:ℂ)*(a-b) ∈ V.nonunits := by
      have hk : (a:ℂ)+b*m-b ∈ V :=
        V.toSubring.sub_mem (V.toSubring.add_mem (intCast_mem _ _) (V.toSubring.mul_mem hb (natCast_mem _ _))) hb
      convert V.nonunits.add_mem (mul_nonunit V hk hj) (mul_nonunit V hb hv) using 1
      ring
    obtain ⟨ha₀,ha'⟩ := inv_of_unit V ha
    exact hab (by simpa [ha₀] using mul_nonunit V ha' hq)
  obtain ⟨hn,hn'⟩ := inv_of_unit V hn
  refine ⟨H,hH,hh,fun hz => hn (by rw [hz,zero_div]),?_⟩
  rwa [inv_div] at hn'

end
end ZilberPink.Legendre.ModularValuation

/-! Normalization of two Hecke sheets at a common cusp. -/

namespace ZilberPink.Legendre.ModularValuation

open CM Delta
noncomputable section

variable (V : ValuationSubring ℂ) {N p e : ℕ} (hN : 0 < N)

private def slope (A : Rep N) : ℕ := A.triple.1*A.triple.1

include hN in
private theorem local_sheet (A : Rep N) :
    LocalTerm V N (2*slope A) (fun w => J (frac A.mat w)) A.phase⁻¹ := by
  let S := Node.repSheet hN A
  have h : A.phase⁻¹ = S.u⁻¹^2 := by
    change ((Q A.triple.2.2 1^2)^A.triple.2.1)⁻¹ = (Q A.triple.2.2 1^A.triple.2.1)⁻¹^2
    rw [inv_pow,pow_right_comm]
  rw [h]
  exact LocalTerm.of_term (term_comp hN S.kp S.ne S.int S.inv S.upper S.nome)

private def lead (r m : ℕ) (a : ℂ) := if m = r then a else 0

include hN in
private theorem use_order {r m : ℕ} {f : ℂ → ℂ} {a : ℂ}
    (h : LocalTerm V N (2*m) f a) (he : m ≤ r) :
    LocalTerm V N (2*r) f (lead r m a) := by
  by_cases hu : m = r
  · simpa [lead,hu] using h
  rw [lead,if_neg hu]
  exact h.promote hN (by omega)

private theorem lead_diff {α : ℂ} (h : 1-α ∈ V.nonunits) (r m : ℕ) :
    lead r m 1 - lead r m α ∈ V.nonunits := by
  by_cases he : m = r <;> simp [lead,he,h]

include hN in
private theorem phase_red (hp : p.Prime) (hm : (p:ℂ) ∈ V.nonunits) (hn : N = (p^e)^2)
    (A : Rep N) : 1-A.phase⁻¹ ∈ V.nonunits := by
  apply reduction_one (e:=e*2) V hp hm
  rw [pow_mul,←hn,inv_pow]
  have hh : A.phase^N = 1 := by
    calc
      _ = A.phase^(A.triple.2.2*A.triple.1) := by rw [mul_comm,(A.triple_prop hN).1]
      _ = 1 := by rw [pow_mul,HeckeLocal.phase_pow hN,one_pow]
  rw [hh,inv_one]

private theorem units {a b : ℂ}
    (ha : a ∉ V.nonunits) (hb : b ∉ V.nonunits) (hab : a-b ∉ V.nonunits)
    {r m n l : ℕ} (hr : m = r ∨ n = r ∨ l = r) (he : ¬ (n = m ∧ l = m)) :
    a*(lead r m 1 - lead r n 1) - b*(lead r m 1 - lead r l 1) ∉ V.nonunits := by
  have hba : b-a ∉ V.nonunits := fun h => hab (by simpa using V.nonunits.neg_mem h)
  by_cases h₁ : m = r <;> by_cases h₂ : n = r <;> by_cases h₃ : l = r <;>
    first | omega | simp [lead,h₁,h₂,h₃,ha,hb,hab]
  simpa [sub_eq_add_neg,add_comm] using hba

include hN in
private theorem unequal (hp : p.Prime) (hm : (p:ℂ) ∈ V.nonunits) (hn : N = (p^e)^2)
    (a b : ℤ) (ha : (a:ℂ) ∉ V.nonunits) (hb : (b:ℂ) ∉ V.nonunits)
    (hab : (a:ℂ)-b ∉ V.nonunits) (A B : Rep N) (he : ¬ (slope A = N ∧ slope B = N)) :
    Normalizable V N (pairFactor a b A B) := by
  let r := max N (max (slope A) (slope B))
  have hj := use_order V hN (LocalTerm.of_term (V:=V) (generator hN).leading) (show N ≤ r by omega)
  have hA := use_order V hN (local_sheet V hN A) (show slope A ≤ r by omega)
  have hB := use_order V hN (local_sheet V hN B) (show slope B ≤ r by omega)
  have hi := intCast_mem V.toSubring a
  have hk := intCast_mem V.toSubring b
  apply normalizable V (((hj.sub hA).smul hi).sub ((hj.sub hB).smul hk))
  intro hx
  have hr : N = r ∨ slope A = r ∨ slope B = r := by omega
  apply units V ha hb hab hr he
  have hf := mul_nonunit V hi (lead_diff V (phase_red V hN hp hm hn A) r (slope A))
  have hg := mul_nonunit V hk (lead_diff V (phase_red V hN hp hm hn B) r (slope B))
  convert V.nonunits.add_mem (V.nonunits.sub_mem hx hf) hg using 1
  ring

include hN in
private theorem equal_diagonals (hn : N = (p^e)^2) (A : Rep N) (hs : slope A = N) :
    A.triple.1 = A.triple.2.2 ∧ A.triple.2.2 = p^e := by
  unfold slope at hs
  have ht : 0 < A.triple.1 := Nat.pos_of_ne_zero (by intro h; rw [h,zero_mul] at hs; omega)
  have he := Nat.eq_of_mul_eq_mul_left ht (hs.trans (A.triple_prop hN).1.symm)
  refine ⟨he,?_⟩
  have hh := hs.trans hn
  rw [he,pow_two] at hh
  exact Nat.mul_self_inj.mp hh

include hN in
private theorem equal (hp : p.Prime) (hm : (p:ℂ) ∈ V.nonunits) (he : 0 < e) (hn : N = (p^e)^2)
    (a b : ℤ) (ha : (a:ℂ) ∉ V.nonunits) (hab : (a:ℂ)-b ∉ V.nonunits)
    (A B : Rep N) (hA : A ∈ primitiveReps N) (h₁ : slope A = N) (h₂ : slope B = N) :
    Normalizable V N (pairFactor a b A B) := by
  obtain ⟨hA',ea⟩ := equal_diagonals hN hn A h₁
  obtain ⟨hB',eb⟩ := equal_diagonals hN hn B h₂
  have hr : IsPrimitiveRoot (Q A.triple.2.2 1^2) A.triple.2.2 := by
    simpa using (Q_root (Nat.zero_lt_of_lt (A.triple_prop hN).2)).pow_of_dvd
      (by decide : 2 ≠ 0) (dvd_mul_right 2 _)
  have hz : IsPrimitiveRoot A.phase⁻¹ (p^e) := by
    rw [←ea]
    exact (hr.pow_of_coprime A.triple.2.1 (coprime_of_mem hN hA hA')).inv
  have hs : A.phase ≠ 1 := inv_ne_one.mp (hz.ne_one (one_lt_pow₀ hp.one_lt he.ne'))
  have hl := LocalTerm.of_term (V:=V) (HeckeLocal.equal_term hN A hA' hs)
  have ha₀ : (a:ℂ) ≠ 0 := fun h => ha (h ▸ V.nonunits.zero_mem)
  let u := 1-A.phase⁻¹
  have hu : u ≠ 0 := sub_ne_zero.mpr (inv_ne_one.mpr hs).symm
  by_cases ht : B.phase = 1
  · refine ⟨2*N,((a:ℂ)*u)⁻¹,?_⟩
    convert hl using 1
    ext w
    rw [pairFactor,scalar_sheet hN B hB' ht,sub_self,mul_zero,sub_zero]
    change ((a:ℂ)*u)⁻¹*_ = _/u
    field_simp
  have hw : (B.phase⁻¹)^(p^e) = 1 := by rw [←eb,inv_pow,HeckeLocal.phase_pow hN,inv_one]
  haveI : NeZero (p^e) := ⟨pow_ne_zero _ hp.ne_zero⟩
  obtain ⟨m,_,hpow⟩ := hz.eq_pow_of_pow_eq_one hw
  obtain ⟨H,hH,eh,hg,hi⟩ := phase_linear V hp hm hz he a b ha hab m
  let v := 1-B.phase⁻¹
  have hv : v ≠ 0 := sub_ne_zero.mpr (inv_ne_one.mpr ht).symm
  have hvu : v = u*H := by unfold v u;rw [←hpow];exact eh
  let g := (a:ℂ)-b*H
  have hh := LocalTerm.of_term (V:=V) (HeckeLocal.equal_second hN A B hA' hB' hs ht hpow.symm)
  have hc : (b:ℂ)*H*(u/g) ∈ V := V.toSubring.mul_mem (V.toSubring.mul_mem (intCast_mem _ _) hH) hi
  have h := hl.add (hh.smul hc)
  simp only [mul_zero,add_zero] at h
  refine ⟨2*N,(u*g)⁻¹,?_⟩
  convert h using 1
  ext w
  let j := J w-J (frac A.mat w)
  let k := J w-J (frac B.mat w)
  change (u*g)⁻¹*((a:ℂ)*j-b*k) = j/u + b*H*(u/g)*((j/u-k/v)/u)
  have hg' : g ≠ 0 := hg
  field_simp
  rw [hvu]
  unfold g
  ring

include hN in
theorem pair_integral_local (hp : p.Prime) (hm : (p:ℂ) ∈ V.nonunits)
    (he : 0 < e) (hn : N = (p^e)^2) {M k : ℕ} (hk : N = k^2*M)
    {x y z : ℂ} (hy : Correspondence N x y)
    (hmin : ∀ L : ℕ, 0 < L → Correspondence L x y → N ≤ L) (hz : Correspondence M x z)
    (a b : ℤ) (ha : (a:ℂ) ∉ V.nonunits) (hb : (b:ℂ) ∉ V.nonunits)
    (hab : (a:ℂ)-b ∉ V.nonunits) (h : (a:ℂ)*(x-y)=(b:ℂ)*(x-z)) : x ∈ V := by
  obtain ⟨w,hw,ex,hw'⟩ := pair_product_zero hN hy hmin hz hk h
  let s := (primitiveReps N).product (Finset.univ : Finset (Rep N))
  have hu (t : Rep N × Rep N) (ht : t ∈ s) : Normalizable V N (pairFactor a b t.1 t.2) := by
    by_cases hh : slope t.1 = N ∧ slope t.2 = N
    · exact equal V hN hp hm he hn a b ha hab _ _ (Finset.mem_product.mp ht).1 hh.1 hh.2
    exact unequal V hN hp hm hn a b ha hb hab _ _ hh
  obtain ⟨n,c,hc⟩ := Normalizable.prod V s hu
  have hf : c * ∏ t ∈ s, pairFactor a b t.1 t.2 w = 0 := by unfold s;rw [hw',mul_zero]
  have hx := hc.mem hN (modular_pair_product hN _ _ _) (by simp [V.mem_nonunits_iff_or,V.one_mem]) hw hf
  exact ex ▸ V.toSubring.add_mem hx (natCast_mem V.toSubring 768)

end
end ZilberPink.Legendre.ModularValuation

/-! At three distinct integer translates in one correspondence class,
the common source is an algebraic integer. -/

namespace ZilberPink.Legendre.ModularValuation

open CM IsogenyHeight Factors
noncomputable section

private theorem min_index (x y : ℂ) (M : ℕ) (hM : 0 < M)
    (h : Correspondence M (jInvariant x) (jInvariant y)) : matchIndex x y ≤ M :=
  Nat.sInf_le ⟨hM,h⟩

variable (V : ValuationSubring ℂ) {x y z : ℂ} {a b : ℤ}

private theorem shift_match (hx : x ∉ twice) (hy : y ∉ twice) (hm : PeriodMatch x y)
    (hi : jInvariant x ∉ V) (ha : a ≠ 0) (he : jInvariant y - jInvariant x = a) :
    ∃ p e : ℕ, p.Prime ∧ (p:ℂ) ∈ V.nonunits ∧ 0 < e ∧ matchIndex x y = (p^e)^2 ∧ (a:ℂ) ∉ V.nonunits := by
  have hd : jInvariant x ≠ jInvariant y := by
    intro h;rw [h,sub_self] at he
    exact ha (Int.cast_eq_zero.mp he.symm)
  have hu := V.inv_mem_nonunits_iff.mpr (Or.inr hi)
  have hl : (jInvariant y-jInvariant x)/jInvariant x ∈ V.nonunits := by
    rw [he,div_eq_mul_inv]
    exact mul_nonunit V (intCast_mem _ _) hu
  obtain ⟨hN,h⟩ := matchIndex_spec hx hy hm
  obtain ⟨p,e,hp,hq,he',hn,_⟩ := close_support V hN h (min_index x y) hd hi hl
  refine ⟨p,e,hp,hq,he',hn,fun hf => ?_⟩
  obtain ⟨r,hr⟩ := (int_small V hp hq a).mp hf
  apply periodMatch_relative_gap V hq hp.ne_zero hx hy hm hd hi
  have h₀ : (p:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  rw [he,hr,Int.cast_mul,Int.cast_natCast,mul_div_mul_left _ _ h₀,div_eq_mul_inv]
  exact mul_nonunit V (intCast_mem _ _) hu

private theorem ordered {p e f : ℕ} (hp : p.Prime) (hp' : (p:ℂ) ∈ V.nonunits)
    (he : 0 < e) (hef : f ≤ e) (hN : matchIndex x y = (p^e)^2) (hM : matchIndex x z = (p^f)^2)
    (hx : x ∉ twice) (hy : y ∉ twice) (hz : z ∉ twice) (hxy : PeriodMatch x y) (hxz : PeriodMatch x z)
    (h₁ : jInvariant y-jInvariant x = a) (h₂ : jInvariant z-jInvariant x = b)
    (ha : (a:ℂ) ∉ V.nonunits) (hb : (b:ℂ) ∉ V.nonunits) (hab : (b:ℂ)-a ∉ V.nonunits) :
    jInvariant x ∈ V := by
  have hk : matchIndex x y = (p^(e-f))^2 * matchIndex x z := by
    rw [hN,hM,←mul_pow,←pow_add,Nat.sub_add_cancel hef]
  obtain ⟨hn,hy'⟩ := matchIndex_spec hx hy hxy
  apply pair_integral_local V hn hp hp' he hN hk hy' (min_index x y) (matchIndex_spec hx hz hxz).2
    b a hb ha hab
  linear_combination (a:ℂ)*h₂ - (b:ℂ)*h₁

/-- Three distinct integer translates in a single isogeny class
must all be algebraic integers. -/
theorem matched_translates_integral (hx : x ∉ twice) (hy : y ∉ twice) (hz : z ∉ twice)
    (hxy : PeriodMatch x y) (hxz : PeriodMatch x z)
    (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b)
    (h₁ : jInvariant y-jInvariant x = a) (h₂ : jInvariant z-jInvariant x = b) :
    IsIntegral ℤ (jInvariant x) := by
  by_contra h
  obtain ⟨S,_,hi⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn
    (show jInvariant x ∉ O.toSubring from h)
  obtain ⟨p,e,hp,hp',he,hN,ha'⟩ := shift_match S hx hy hxy hi ha h₁
  obtain ⟨q,f,hq,hq',hf,hM,hb'⟩ := shift_match S hx hz hxz hi hb h₂
  have ep := prime_eq_of_nonunits S hp hq hp' hq'
  subst q
  have hyz : PeriodMatch y z := Related.trans (Related.symm hxy) hxz
  have hj : jInvariant y ∉ S := by
    intro he'
    apply hi
    rw [show jInvariant x = jInvariant y-(a:ℂ) by linear_combination -h₁]
    exact S.toSubring.sub_mem he' (intCast_mem _ _)
  have hh : jInvariant z-jInvariant y = ((b-a:ℤ):ℂ) := by
    rw [Int.cast_sub];linear_combination h₂-h₁
  obtain ⟨_,_,_,_,_,_,ht⟩ := shift_match S hy hz hyz hj (sub_ne_zero.mpr hab.symm) hh
  rw [Int.cast_sub] at ht
  rcases le_total f e with hfe|hef
  · exact hi (ordered S hp hp' he hfe hN hM hx hy hz hxy hxz h₁ h₂ ha' hb' ht)
  exact hi (ordered S hp hp' hf hef hM hN hx hz hy hxz hxy h₂ h₁ hb' ha'
    (fun hu => ht (by simpa using S.nonunits.neg_mem hu)))

end
end ZilberPink.Legendre.ModularValuation
