import Mathlib.RingTheory.Valuation.LocalSubring
import ZilberPink.CMHeckePermutation
import ZilberPink.CMJetApprox
import ZilberPink.CMRemainder
import ZilberPink.CMSubstitution
import ZilberPink.CMTriangular
import ZilberPink.ModularValuationTransport

/-!
# Cusp coefficients in a valuation ring

Constants in the valuation ring and expansions with algebraic integer
coefficients generate an algebra closed under removal of a leading
term. Subtracting powers of the modular invariant gives a polynomial
over the valuation ring. A unit leading coefficient then forces the
invariant at every zero to lie in the ring.
-/

namespace ZilberPink.Legendre.CM

open Filter Polynomial
open scoped Topology
noncomputable section

/-- Allow finite polynomial combinations with coefficients in the valuation ring. -/
inductive LocalSeries (V : ValuationSubring ℂ) (N : ℕ) : (ℂ → ℂ) → Prop
  | integral {f} : Expansion cusp (Q N) f → LocalSeries V N f
  | const {c} : c ∈ V → LocalSeries V N (fun _ => c)
  | add {f g} : LocalSeries V N f → LocalSeries V N g → LocalSeries V N (fun z => f z + g z)
  | mul {f g} : LocalSeries V N f → LocalSeries V N g → LocalSeries V N (fun z => f z * g z)

variable {V : ValuationSubring ℂ} {N n m : ℕ} {f g : ℂ → ℂ} {a b c z : ℂ}

private theorem LocalSeries.next (h : LocalSeries V N f) :
    ∃ c ∈ V, Tendsto f cusp (𝓝 c) ∧ LocalSeries V N (tail (Q N) f c) := by
  induction h with
  | integral h =>
    obtain ⟨a,ha,ht⟩ := h.coeff
    haveI : IsIntegrallyClosedIn V.toSubring ℂ := inferInstanceAs (IsIntegrallyClosedIn V ℂ)
    have hi : IsIntegral ℤ a := ha
    exact ⟨a,Subring.isIntegrallyClosedIn_iff.mp inferInstance hi.tower_top,ht,.integral (h.next ht)⟩
  | const hc =>
    refine ⟨_,hc,tendsto_const_nhds,?_⟩
    convert LocalSeries.const (N:=N) V.zero_mem using 1
    ext; simp [tail]
  | add hf hg ihf ihg =>
    obtain ⟨a,ha,ht,hs⟩ := ihf
    obtain ⟨b,hb,hu,hr⟩ := ihg
    refine ⟨_,V.toSubring.add_mem ha hb,ht.add hu,?_⟩
    convert hs.add hr using 1
    ext z
    unfold tail
    ring
  | mul hf hg ihf ihg =>
    obtain ⟨a,ha,ht,hs⟩ := ihf
    obtain ⟨b,hb,hu,hr⟩ := ihg
    refine ⟨_,V.toSubring.mul_mem ha hb,ht.mul hu,?_⟩
    convert (hs.mul hg).add ((LocalSeries.const ha).mul hr) using 1
    ext z
    unfold tail
    ring

/-- The pole order is at most `n`. A zero coefficient allows a lower order. -/
structure LocalTerm (V : ValuationSubring ℂ) (N n : ℕ) (f : ℂ → ℂ) (a : ℂ) : Prop where
  series : LocalSeries V N (cleared (Q N) n f)
  limit : Tendsto (cleared (Q N) n f) cusp (𝓝 a)

namespace LocalTerm

theorem of_term (h : Term (Q N) n f a) : LocalTerm V N n f a :=
  ⟨.integral h.series,h.limit⟩

theorem smul (h : LocalTerm V N n f a) (hc : c ∈ V) :
    LocalTerm V N n (fun z => c*f z) (c*a) := by
  have he : cleared (Q N) n (fun z => c*f z) = fun z => c*cleared (Q N) n f z := by
    ext; unfold cleared; ring
  constructor <;> rw [he]
  · exact (LocalSeries.const hc).mul h.series
  · exact h.limit.const_mul c

theorem add (h : LocalTerm V N n f a) (k : LocalTerm V N n g b) :
    LocalTerm V N n (fun z => f z+g z) (a+b) := by
  have he : cleared (Q N) n (fun z => f z+g z) = fun z => cleared (Q N) n f z + cleared (Q N) n g z := by
    ext; unfold cleared; ring
  constructor <;> rw [he]
  · exact h.series.add k.series
  · exact h.limit.add k.limit

theorem sub (h : LocalTerm V N n f a) (k : LocalTerm V N n g b) :
    LocalTerm V N n (fun z => f z-g z) (a-b) := by
  simpa only [neg_one_mul,sub_eq_add_neg] using h.add (k.smul (V.toSubring.neg_mem V.one_mem))

theorem mul (h : LocalTerm V N n f a) (k : LocalTerm V N m g b) :
    LocalTerm V N (n+m) (fun z => f z*g z) (a*b) := by
  have he : cleared (Q N) (n+m) (fun z => f z*g z) =
      fun z => cleared (Q N) n f z * cleared (Q N) m g z := by
    ext; unfold cleared; ring
  constructor <;> rw [he]
  · exact h.series.mul k.series
  · exact h.limit.mul k.limit

theorem promote (h : LocalTerm V N n f a) (hN : 0 < N) (hm : n < m) : LocalTerm V N m f 0 := by
  have hk := (Term.const (q:=Q N) O.one_mem).raise (Q_limit hN) (Q_ne N) (Nat.sub_pos_of_lt hm)
  simpa only [Nat.sub_add_cancel hm.le,one_mul,zero_mul] using (of_term hk).mul h

private theorem lower (h : LocalTerm V N (n+1) f 0) : LocalSeries V N (cleared (Q N) n f) := by
  obtain ⟨a,_,ht,hs⟩ := h.series.next
  rw [tendsto_nhds_unique ht h.limit] at hs
  convert hs using 1
  ext z
  simp only [tail,cleared,sub_zero,pow_succ',mul_assoc,mul_div_cancel_left₀ _ (Q_ne N z)]

private theorem orders (h : LocalTerm V N n f a) (hN : 0 < N) (hf : Modular f) (ha : a ≠ 0) :
    2*N ∣ n := by
  have hs : Tendsto (fun z : ℂ => z+1) cusp cusp := tendsto_comap_iff.mpr (by
    simpa [Function.comp_def] using im_cusp)
  have he : (fun z => Q N 1 ^ n * cleared (Q N) n f z) =ᶠ[cusp]
      cleared (Q N) n f ∘ (fun z => z+1) := by
    filter_upwards [cusp_pos] with z hz
    simp only [Function.comp_apply,cleared,Q_shift,mul_pow,hf.shift z hz,mul_assoc]
  have hh := tendsto_nhds_unique ((h.limit.const_mul (Q N 1 ^ n)).congr' he) (h.limit.comp hs)
  apply (Q_root hN).dvd_of_pow_eq_one
  exact mul_right_cancel₀ ha (hh.trans (one_mul a).symm)

theorem subtractPower (h : LocalTerm V N (n+1) f a) (hN : 0 < N) (he : n+1 = 2*N*m) :
    LocalSeries V N (cleared (Q N) n (fun z => f z - a * Delta.J z ^ m)) := by
  obtain ⟨c,hc,ht,_⟩ := h.series.next
  rw [tendsto_nhds_unique ht h.limit] at hc
  have hk : LocalTerm V N (n+1) (fun z => a * Delta.J z ^ m) a := by
    simpa only [he,one_pow,mul_one] using (of_term ((Delta.generator hN).leading.pow m)).smul hc
  have hs := h.sub hk
  rw [sub_self] at hs
  exact hs.lower

/-- The pole order bounds the degree over the valuation ring. -/
theorem polynomial (hN : 0 < N) (hf : Modular f) (he : LocalSeries V N (cleared (Q N) n f)) :
    ∃ p : Polynomial V.toSubring, 2*N * p.natDegree ≤ n ∧
      ∀ z : ℂ, 0 < z.im → aeval (Delta.J z) p = f z := by
  induction n generalizing f with
  | zero =>
    obtain ⟨c,hc,ht,_⟩ := he.next
    have hh : Tendsto f cusp (𝓝 c) := by
      simpa only [show cleared (Q N) 0 f = f from funext fun _ => by simp [cleared]] using ht
    exact ⟨C ⟨c,hc⟩,by simp,fun z hz => by rw [aeval_C,hf.constant hh z hz]; rfl⟩
  | succ n ih =>
    obtain ⟨c,hc,ht,_⟩ := he.next
    have hu : LocalTerm V N (n+1) f c := ⟨he,ht⟩
    by_cases hc' : c = 0
    · subst c
      obtain ⟨p,hp,hh⟩ := ih hf hu.lower
      exact ⟨p,hp.trans (Nat.le_succ _),hh⟩
    obtain ⟨k,hk⟩ := hu.orders hN hf hc'
    obtain ⟨p,hp,hh⟩ := ih (hf.subtractPower Delta.modular_J c k) (hu.subtractPower hN hk)
    let a : V.toSubring := ⟨c,hc⟩
    have hpk : p.natDegree < k := lt_of_mul_lt_mul_left (by omega : 2*N*p.natDegree < 2*N*k) (Nat.zero_le _)
    have hd : (C a * X^k + p).natDegree ≤ k :=
      (natDegree_add_le ..).trans (max_le ((natDegree_C_mul_le ..).trans_eq (natDegree_X_pow k)) hpk.le)
    refine ⟨C a * X^k + p,(Nat.mul_le_mul_left _ hd).trans_eq hk.symm,fun z hz => ?_⟩
    rw [map_add,map_mul,map_pow,aeval_C,aeval_X,hh z hz]
    change c * Delta.J z ^ k + (f z - c * Delta.J z ^ k) = _
    ring

/-- At a zero of a modular function with unit leading coefficient,
the shifted invariant belongs to the valuation ring. -/
theorem mem (h : LocalTerm V N n f a) (hN : 0 < N) (hf : Modular f) (ha : a ∉ V.nonunits)
    (hz : 0 < z.im) (he : f z = 0) : Delta.J z ∈ V := by
  rw [V.mem_nonunits_iff_or,not_or,not_not] at ha
  cases n with
  | zero =>
    have hh : Tendsto f cusp (𝓝 a) := by
      simpa only [show cleared (Q N) 0 f = f from funext fun _ => by simp [cleared]] using h.limit
    exact (ha.1 ((hf.constant hh z hz).symm.trans he)).elim
  | succ n =>
    obtain ⟨k,hk⟩ := h.orders hN hf ha.1
    obtain ⟨p,hp,hu⟩ := polynomial hN (hf.subtractPower Delta.modular_J a k) (h.subtractPower hN hk)
    let b : V.toSubring := ⟨a⁻¹,ha.2⟩
    have hpk : p.natDegree < k := lt_of_mul_lt_mul_left (by omega : 2*N*p.natDegree < 2*N*k) (Nat.zero_le _)
    have hd : (C b * p).natDegree < k := (natDegree_C_mul_le ..).trans_lt hpk
    have hm : (X ^ k + C b * p).Monic := monic_X_pow_add (degree_le_natDegree.trans_lt (by exact_mod_cast hd))
    haveI : IsIntegrallyClosedIn V.toSubring ℂ := inferInstanceAs (IsIntegrallyClosedIn V ℂ)
    change Delta.J z ∈ V.toSubring
    apply Subring.isIntegrallyClosedIn_iff.mp inferInstance
    refine ⟨_,hm,?_⟩
    change aeval (Delta.J z) (X ^ k + C b * p) = 0
    rw [map_add,map_mul,map_pow,aeval_X,aeval_C,hu z hz]
    change Delta.J z ^ k + a⁻¹ * (f z - a * Delta.J z ^ k) = 0
    rw [he]
    field_simp [ha.1]
    ring

end LocalTerm
end
end ZilberPink.Legendre.CM

/-!
# Local divisibility for Hecke sheets with equal pole order

The nonzero difference of leading coefficients divides the
residue characteristic. Dividing the entire difference of the
two sheets by that coefficient preserves integrality at the cusp.
-/

namespace ZilberPink.Legendre.CM.HeckeLocal

open Filter Delta
open scoped Topology
noncomputable section

/-- Any integer in the maximal ideal is divisible in the valuation
ring by every nonzero difference between one and a root of unity. -/
theorem root_quotient_mem {p n : ℕ} {V : ValuationSubring ℂ} (hp : (p:ℂ) ∈ V.nonunits)
    (hn : 0 < n) {ζ : ℂ} (hζ : ζ^n = 1) (hne : ζ ≠ 1) : (p:ℂ)/(1-ζ) ∈ V := by
  have hi : IsIntegral ℤ ζ := root_integral hn hζ
  have : IsIntegrallyClosedIn V.toSubring ℂ := inferInstanceAs (IsIntegrallyClosedIn V ℂ)
  have hz : ζ ∈ V.toSubring := Subring.isIntegrallyClosedIn_iff.mp inferInstance hi.tower_top
  have ho : 0 < orderOf ζ := Nat.pos_of_dvd_of_pos (orderOf_dvd_of_pow_eq_one hζ) hn
  obtain ⟨q,hq,d,hd⟩ := Nat.exists_prime_and_dvd (show orderOf ζ ≠ 1 by
    intro h
    exact hne (by simpa [h] using pow_orderOf_eq_one ζ))
  have hdpos : 0 < d := Nat.pos_of_ne_zero (by rintro rfl; simp [hd] at ho)
  have he : (ζ^d)^q = 1 := by rw [←pow_mul,mul_comm,←hd,pow_orderOf_eq_one]
  have hnd : ζ^d ≠ 1 := by
    intro h
    have hu := Nat.le_of_dvd hdpos (orderOf_dvd_of_pow_eq_one h)
    rw [hd] at hu
    nlinarith only [hu,hdpos,hq.one_lt]
  have hdiv (i : ℕ) : (1-ζ^i)/(1-ζ) ∈ V.toSubring := by
    rw [←neg_sub (ζ^i),←neg_sub ζ,neg_div_neg_eq,←geom_sum_eq hne]
    exact V.toSubring.sum_mem fun j _ => V.toSubring.pow_mem hz j
  have ha : (q:ℂ)/(1-ζ) ∈ V.toSubring := by
    have hh : ∑ i ∈ Finset.range q, (1-(ζ^d)^i) = (q:ℂ) := by
      rw [Finset.sum_sub_distrib,geom_sum_eq hnd,he]
      simp
    rw [←hh,Finset.sum_div]
    exact V.toSubring.sum_mem fun i _ => by rw [←pow_mul];exact hdiv _
  by_cases h : q ∣ p
  · obtain ⟨l,rfl⟩ := h
    rw [Nat.cast_mul,mul_comm,mul_div_assoc]
    exact V.toSubring.mul_mem (natCast_mem V.toSubring l) ha
  have hq' : (q:ℂ)⁻¹ ∈ V := by
    by_contra hu
    have hv := V.mem_nonunits_iff_or.mpr (Or.inr hu)
    have hh := Nat.gcd_eq_gcd_ab q p
    rw [(hq.coprime_iff_not_dvd.mpr h).gcd_eq_one] at hh
    have ht : (1:ℂ) = q*(Nat.gcdA q p:ℂ) + p*(Nat.gcdB q p:ℂ) := by exact_mod_cast hh
    have h₁ : (1:ℂ) ∈ V.nonunits := by
      rw [ht]
      simpa only [zsmul_eq_mul,mul_comm] using
        V.nonunits.add_mem (V.nonunits.zsmul_mem hv (Nat.gcdA q p)) (V.nonunits.zsmul_mem hp (Nat.gcdB q p))
    simp [V.mem_nonunits_iff_or,V.one_mem] at h₁
  have hqn : (q:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne_zero
  rw [show (p:ℂ)/(1-ζ) = p*((q:ℂ)⁻¹*(q/(1-ζ))) by rw [←mul_div_assoc,inv_mul_cancel₀ hqn,mul_one_div]]
  exact V.toSubring.mul_mem (natCast_mem V.toSubring p) (V.toSubring.mul_mem hq' ha)

variable {N : ℕ}

theorem phase_pow (hN : 0 < N) (A : Rep N) : A.phase^A.triple.2.2 = 1 := by
  have hd := (Nat.zero_le _).trans_lt (A.triple_prop hN).2
  rw [Rep.phase,pow_right_comm,←pow_mul _ 2 _,(Q_root hd).pow_eq_one,one_pow]

private def parameter (z : ℂ) := Q 1 z ^ 2

private theorem parameter_eq (hN : 0 < N) (z : ℂ) : parameter z = Q N z ^ (2*N) := by
  have h : Q 1 z = nome z := by simpa using Q_pow Nat.zero_lt_one z
  rw [parameter,h,mul_comm 2 N,pow_mul,Q_pow hN]

/-- Translation by one kills every odd power of the nome. -/
private theorem even_series {f : ℂ → ℂ} (hf : Expansion cusp (Q 1) f)
    (he : ∀ z : ℂ, 0 < z.im → f (z+1) = f z) : Expansion cusp parameter f := by
  have hs : Tendsto (fun z : ℂ => z+1) cusp cusp := tendsto_comap_iff.mpr (by
    simpa [Function.comp_def] using im_cusp)
  intro n
  induction n generalizing f with
  | zero => trivial
  | succ n ih =>
    obtain ⟨c,hc,ht⟩ := hf.coeff
    have hh := hf.next ht
    obtain ⟨d,_,hd⟩ := hh.coeff
    have hneg : (fun z => -tail (Q 1) f c z) =ᶠ[cusp] tail (Q 1) f c ∘ (fun z => z+1) := by
      filter_upwards [cusp_pos] with z hz
      simp only [Function.comp_apply,tail,he z hz,Q_one_neg,div_neg]
    have hzero : d = 0 := by
      have h := tendsto_nhds_unique (hd.neg.congr' hneg) (hd.comp hs)
      linear_combination -h / 2
    rw [hzero] at hd
    refine ⟨c,hc,ht,ih ((hh.next hd).congr' ?_) ?_⟩
    · exact .of_forall fun z => by simp only [tail,parameter,sub_zero,div_div,pow_two]
    intro z hz
    simp only [tail,parameter,Q_one_neg,he z hz,neg_sq]

private structure Sheet where
  F : ℂ → ℂ
  u : ℂ
  shift : ∀ z, parameter (F z) = u*parameter z
  limit : Tendsto F cusp cusp
  integral : u ∈ O
  nonzero : u ≠ 0
  diff : 1-u⁻¹ ≠ 0

private def sheet (hN : 0 < N) (A : Rep N)
    (heq : A.triple.1 = A.triple.2.2) (hne : A.phase ≠ 1) : Sheet := by
  let d := A.triple.2.2
  let b := A.triple.2.1
  have hd : 0 < d := (Nat.zero_le _).trans_lt (A.triple_prop hN).2
  have he (z : ℂ) : frac A.mat z = triangle d b d z := by
    obtain ⟨h₁,h₂,h₃⟩ := A.entries hN
    simp [frac,row,triangle,d,b,A.low,←h₁,←h₂,←h₃,heq]
  refine ⟨frac A.mat,A.phase,?_,?_,root_integral hd (phase_pow hN A),
    pow_ne_zero _ (pow_ne_zero _ (Q_ne _ _)),sub_ne_zero.mpr (Ne.symm (inv_ne_one.mpr hne))⟩
  · intro z
    have hh (t : ℂ) : parameter t = nome t^2 := by
      unfold parameter
      rw [←Q_pow Nat.zero_lt_one,pow_one]
    rw [hh,hh,he,nome_triangle hd b hd,Q_pow (mul_pos hd hd),mul_pow,pow_right_comm]
    rfl
  exact tendsto_comap_iff.mpr (by simpa [Function.comp_def,he,triangle,hd.ne'] using im_cusp)

namespace Sheet

variable (A B : Sheet)

private def weight (n : ℕ) := (1-A.u⁻¹*A.u^n)/(1-A.u⁻¹)

private theorem start : A.weight 0 = 1 := by simp [weight,A.diff]

private theorem next (n : ℕ) : A.weight (n+1) = A.weight n - A.u^n := by
  unfold weight
  rw [div_eq_iff A.diff,sub_mul,div_mul_cancel₀ _ A.diff,pow_succ]
  field_simp [A.nonzero]
  ring

private theorem weight_mem (n : ℕ) : A.weight n ∈ O := by
  induction n with
  | zero => rw [start];exact O.one_mem
  | succ n ih => rw [next];exact O.sub_mem ih (O.pow_mem A.integral _)

private theorem second_mem {m : ℕ} (hm : B.u⁻¹ = (A.u⁻¹)^m) (n : ℕ) :
    (A.weight n - B.weight n)/(1-A.u⁻¹) ∈ O := by
  have he : B.u = A.u^m := inv_injective (by rwa [←inv_pow])
  have ha (i : ℕ) : (1-A.u^i)/(1-A.u⁻¹) ∈ O := by
    simpa only [weight,pow_succ',inv_mul_cancel_left₀ A.nonzero] using A.weight_mem (i+1)
  induction n with
  | zero => simp only [start,sub_self,zero_div];exact O.zero_mem
  | succ n ih =>
    rw [next,next,he,←pow_mul]
    convert O.add_mem ih (O.sub_mem (ha n) (ha (m*n))) using 1
    ring

private def layer (n : ℕ) (f : ℂ → ℂ) (z : ℂ) :=
  (f z - A.u⁻¹*A.u^n*f (A.F z))/(1-A.u⁻¹)

private theorem layer_limit (n : ℕ) {f : ℂ → ℂ} {c : ℂ} (h : Tendsto f cusp (𝓝 c)) :
    Tendsto (A.layer n f) cusp (𝓝 (A.weight n * c)) := by
  unfold weight
  rw [show (1-A.u⁻¹*A.u^n)/(1-A.u⁻¹)*c = (c-A.u⁻¹*A.u^n*c)/(1-A.u⁻¹) by ring]
  exact (h.sub ((h.comp A.limit).const_mul _)).div_const _

private theorem layer_next (n : ℕ) (f : ℂ → ℂ) (c z : ℂ) :
    A.layer (n+1) (tail parameter f c) z = (A.layer n f z - A.weight n*c) / parameter z := by
  have hp : parameter z ≠ 0 := pow_ne_zero _ (Q_ne _ _)
  unfold layer tail weight
  rw [A.shift,pow_succ]
  field_simp [A.nonzero]
  ring

/-- Advancing by one power of the parameter twists each sheet by its phase. -/
private theorem series {s t : ℂ} (h : ∀ n, s*A.weight n + t*B.weight n ∈ O)
    {f : ℂ → ℂ} (hf : Expansion cusp parameter f) (n : ℕ) :
    Expansion cusp parameter (fun z => s*A.layer n f z+t*B.layer n f z) := by
  intro k
  induction k generalizing n f with
  | zero => trivial
  | succ k ih =>
    obtain ⟨c,hc,hl⟩ := hf.coeff
    refine ⟨s*(A.weight n*c)+t*(B.weight n*c),?_,
      ((A.layer_limit n hl).const_mul s).add ((B.layer_limit n hl).const_mul t),?_⟩
    · rw [←mul_assoc,←mul_assoc,←add_mul]
      exact O.mul_mem (h n) hc
    refine (ih (hf.next hl) (n+1)).congr' (.of_forall fun z => ?_)
    dsimp only
    rw [layer_next,layer_next,tail]
    ring

private def gap (z : ℂ) := (J z - J (A.F z))/(1-A.u⁻¹)

private theorem layer_zero (z : ℂ) : A.layer 0 (cleared (Q 1) 2 J) z = parameter z * A.gap z := by
  simp only [layer,pow_zero,mul_one,gap]
  change (parameter z * J z - A.u⁻¹*(parameter (A.F z)*J (A.F z)))/(1-A.u⁻¹) = _
  rw [A.shift,mul_assoc,inv_mul_cancel_left₀ A.nonzero]
  ring

private theorem term (hN : 0 < N) (s t : ℂ) (h : ∀ n, s*A.weight n + t*B.weight n ∈ O) :
    Term (Q N) (2*N) (fun z => s*A.gap z+t*B.gap z) (s+t) := by
  let f := cleared (Q 1) 2 J
  have hf : Term (Q 1) 2 J 1 := (generator Nat.zero_lt_one).leading
  have hp : Expansion cusp parameter f :=
    even_series hf.series (fun z h => by simp only [f,cleared,Q_one_neg,modular_J.shift z h,neg_sq])
  let g := fun z => s*A.layer 0 f z + t*B.layer 0 f z
  have hg : Expansion cusp parameter g := A.series B h hp 0
  have hlim : Tendsto g cusp (𝓝 (s+t)) := by
    have hh := ((A.layer_limit 0 hf.limit).const_mul s).add ((B.layer_limit 0 hf.limit).const_mul t)
    simpa only [start,mul_one] using hh
  have hs : Expansion cusp (Q N) g := by
    have hk := (Expansion.parameter (Q_limit hN) (.of_forall (Q_ne N))).pow (2*N-1)
    refine hg.comp (s:=id) tendsto_id hk (.of_forall fun z => ?_)
    rw [id_eq,parameter_eq hN,←pow_succ',Nat.sub_add_cancel (by omega : 1 ≤ 2*N)]
    exact ⟨rfl,pow_ne_zero _ (Q_ne _ _)⟩
  refine Term.of_eq hs hlim (.of_forall fun z => ?_)
  dsimp only [g,f]
  rw [layer_zero,layer_zero,parameter_eq hN,cleared]
  ring

end Sheet

/-- The normalized difference of two sheets of equal slope has
an integral cusp expansion with leading coefficient one. -/
theorem equal_term (hN : 0 < N) (A : Rep N)
    (heq : A.triple.1 = A.triple.2.2) (hne : A.phase ≠ 1) :
    Term (Q N) (2*N) (fun z => (J z - J (frac A.mat z))/(1-A.phase⁻¹)) 1 := by
  let a := sheet hN A heq hne
  have ht := a.term a hN 1 0 (fun n => by simpa only [one_mul,zero_mul,add_zero] using a.weight_mem n)
  simp only [one_mul,zero_mul,add_zero] at ht
  exact ht

/-- When the second phase is a power of the first, the two
geometric sums agree modulo the first phase difference. -/
theorem equal_second (hN : 0 < N) (A B : Rep N)
    (ha : A.triple.1 = A.triple.2.2) (hb : B.triple.1 = B.triple.2.2)
    (hna : A.phase ≠ 1) (hnb : B.phase ≠ 1) {m : ℕ} (hm : B.phase⁻¹ = (A.phase⁻¹)^m) :
    Term (Q N) (2*N) (fun z => ((J z-J (frac A.mat z))/(1-A.phase⁻¹) -
      (J z-J (frac B.mat z))/(1-B.phase⁻¹))/(1-A.phase⁻¹)) 0 := by
  let a := sheet hN A ha hna
  let b := sheet hN B hb hnb
  let s := (1-a.u⁻¹)⁻¹
  have he (x y : ℂ) : s*x + (-s)*y = (x-y)/(1-a.u⁻¹) := by unfold s;ring
  have ht := a.term b hN s (-s) (fun n => by rw [he];exact a.second_mem b hm n)
  simp only [he,add_neg_cancel] at ht
  exact ht

end
end ZilberPink.Legendre.CM.HeckeLocal

/-!
# Relative separation of matched modular invariants at a finite place

If the first invariant lies outside a valuation ring of residue
characteristic `p > 0`, the relative difference of two distinct matched
values cannot belong to `p` times the maximal ideal. The proof normalizes
each factor of the modular product before subtracting its principal part.
-/

namespace ZilberPink.Legendre.ModularValuation

open CM Delta
noncomputable section

variable (V : ValuationSubring ℂ) {N p : ℕ} {x y : ℂ}

theorem mul_nonunit (hx : x ∈ V) (hy : y ∈ V.nonunits) : x*y ∈ V.nonunits := by
  let a : V := ⟨x,hx⟩
  let b : V := ⟨y,V.nonunits_subset hy⟩
  exact V.coe_mem_nonunits_iff.mpr ((IsLocalRing.maximalIdeal V).mul_mem_left a
    ((V.coe_mem_nonunits_iff (a:=b)).mp hy))

private theorem add_one_unit (h : x ∈ V.nonunits) : 1+x ∉ V.nonunits := by
  intro he
  have hh := V.nonunits.sub_mem he h
  simp [V.mem_nonunits_iff_or,V.one_mem] at hh

theorem scalar_sheet (hN : 0 < N) (A : Rep N)
    (h : A.triple.1 = A.triple.2.2) (he : A.phase = 1) (z : ℂ) : frac A.mat z = z := by
  have hb := (A.triple_prop hN).2
  have hd := Nat.zero_lt_of_lt hb
  have hr : IsPrimitiveRoot (Q A.triple.2.2 1^2) A.triple.2.2 := by
    simpa using (Q_root hd).pow_of_dvd (by decide : 2 ≠ 0) (dvd_mul_right 2 _)
  have he' := hr.pow_inj hb hd (he.trans (pow_zero _).symm)
  obtain ⟨h₁,h₂,h₃⟩ := A.entries hN
  simp [frac,row,A.low,← h₁,← h₂,← h₃,h,he',hd.ne']

private def factor (u : ℂ) (A : Rep N) (z : ℂ) :=
  (J z - J (frac A.mat z)) + u*(J z + 768)

private theorem product_eq (N : ℕ) (u z : ℂ) :
    (∏ A : Rep N, factor u A z) = heckeProduct N (J z + u*(J z + 768)) z := by
  apply Finset.prod_congr rfl
  intro A _
  unfold factor
  ring

private theorem modular_product (hN : 0 < N) (u c : ℂ) :
    Modular (fun z => c * ∏ A : Rep N, factor u A z) := by
  constructor
  · intro z hz
    refine analyticAt_const.mul (Finset.analyticAt_fun_prod _ fun A _ => ?_)
    have h := modular_J.analytic z hz
    have k := (modular_J.analytic _ (frac_pos (A.det_pos hN) hz)).comp (analytic_frac (A.det_pos hN) hz)
    exact (h.sub k).add (analyticAt_const.mul (h.add analyticAt_const))
  · intro z hz
    rw [product_eq,product_eq,modular_J.inv z hz,(modular_heckeProduct hN _).inv z hz]
  · intro z hz
    rw [product_eq,product_eq,modular_J.shift z hz,(modular_heckeProduct hN _).shift z hz]

private theorem sheet_leader (A : Rep N) (hN : 0 < N) :
    ∃ b, Term (Q N) (2*(A.triple.1*A.triple.1)) (fun z => J (frac A.mat z)) b ∧
      -b ∉ V.nonunits := by
  let S := Node.repSheet hN A
  refine ⟨S.u⁻¹^2,term_comp hN S.kp S.ne S.int S.inv S.upper S.nome,?_⟩
  rw [V.mem_nonunits_iff_or,not_or,not_not]
  refine ⟨neg_ne_zero.mpr (pow_ne_zero 2 (inv_ne_zero S.ne)),?_⟩
  rw [inv_neg,inv_pow,inv_inv]
  haveI : IsIntegrallyClosedIn V.toSubring ℂ := inferInstanceAs (IsIntegrallyClosedIn V ℂ)
  exact V.toSubring.neg_mem (V.toSubring.pow_mem (mem_of_integral V.toSubring S.int) _)

private theorem invariant_leader (hN : 0 < N) :
    Term (Q N) (2*N) (fun z => J z + 768) 1 := by
  have h := (Term.const (q:=Q N) (O.natCast_mem 768)).raise (Q_limit hN) (Q_ne _) (by omega : 0 < 2*N)
  simpa using (generator hN).leading.add h

/-- The normalization scale need not belong to the valuation ring. -/
def Normalizable (N : ℕ) (f : ℂ → ℂ) : Prop :=
  ∃ (k : ℕ) (c : ℂ), LocalTerm V N k (fun z => c*f z) 1

theorem normalizable {k : ℕ} {f : ℂ → ℂ} {a : ℂ}
    (h : LocalTerm V N k f a) (ha : a ∉ V.nonunits) : Normalizable V N f := by
  rw [V.mem_nonunits_iff_or,not_or,not_not] at ha
  exact ⟨k,a⁻¹,by simpa only [inv_mul_cancel₀ ha.1] using h.smul ha.2⟩

theorem Normalizable.prod {ι : Type} {f : ι → ℂ → ℂ}
    (s : Finset ι) (h : ∀ i ∈ s, Normalizable V N (f i)) :
    Normalizable V N (fun z => ∏ i ∈ s, f i z) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨0,1,?_⟩
    simpa using LocalTerm.of_term (V:=V) (Term.const (q:=Q N) O.one_mem)
  | insert i s hi ih =>
    obtain ⟨m,a,ha⟩ := h i (Finset.mem_insert_self ..)
    obtain ⟨n,b,hb⟩ := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
    refine ⟨m+n,a*b,?_⟩
    simpa only [Finset.prod_insert hi,mul_one,mul_mul_mul_comm] using ha.mul hb

private theorem normalize_factor (hN : 0 < N) (A : Rep N)
    {u : ℂ} (hu : u ∈ V.nonunits) (hne : u ≠ 0)
    (hdiv : A.triple.1 = A.triple.2.2 → A.phase ≠ 1 → u/(1-A.phase⁻¹) ∈ V.nonunits) :
    Normalizable V N (factor u A) := by
  have hJ := LocalTerm.of_term (V:=V) (generator hN).leading
  have hj := LocalTerm.of_term (V:=V) (invariant_leader hN)
  have huj := hj.smul (V.nonunits_subset hu)
  obtain ⟨c,hc,hic⟩ := sheet_leader V A hN
  have hA := LocalTerm.of_term (V:=V) hc
  rcases lt_trichotomy (A.triple.1*A.triple.1) N with hl | he | hl
  · have h := (hJ.sub (hA.promote hN (by omega : 2*(A.triple.1*A.triple.1) < 2*N))).add huj
    simp only [sub_zero,mul_one] at h
    exact normalizable V h (add_one_unit V hu)
  · have ha : 0 < A.triple.1 := Nat.pos_of_ne_zero (fun h => by simp [h] at he; omega)
    have he' := Nat.eq_of_mul_eq_mul_left ha (he.trans (A.triple_prop hN).1.symm)
    by_cases hs : A.phase = 1
    · refine ⟨2*N,u⁻¹,?_⟩
      simpa only [factor,scalar_sheet hN A he' hs,sub_self,zero_add,inv_mul_cancel_left₀ hne] using hj
    -- Both poles have order 2N. Dividing by the phase difference
    -- leaves the extra coefficient u/d in the maximal ideal.
    let d := 1-A.phase⁻¹
    have hv : u/d ∈ V.nonunits := hdiv he' hs
    have ht := (LocalTerm.of_term (V:=V) (HeckeLocal.equal_term hN A he' hs)).add
      (hj.smul (V.nonunits_subset hv))
    simp only [mul_one] at ht
    obtain ⟨k,a,ht'⟩ := normalizable V ht (add_one_unit V hv)
    refine ⟨k,a/d,?_⟩
    convert ht' using 1
    ext z
    unfold factor d
    ring
  · have hh : 2*N < 2*(A.triple.1*A.triple.1) := by omega
    have h := ((hJ.promote hN hh).sub hA).add (huj.promote hN hh)
    simp only [zero_sub,add_zero] at h
    exact normalizable V h hic

/-- A modular subproduct vanishing at a nonintegral invariant must
have an equal-order sheet whose nontrivial phase gap has valuation
at least that of the relative gap. -/
theorem phase_obstruction (hN : 0 < N) (s : Finset (Rep N)) {u z : ℂ}
    (hu : u ∈ V.nonunits) (hne : u ≠ 0)
    (hm : ∀ c : ℂ, Modular (fun w => c * ∏ A ∈ s, ((J w-J (frac A.mat w))+u*(J w+768))))
    (hz : 0 < z.im) (hx : J z+768 ∉ V)
    (hf : (∏ A ∈ s, ((J z-J (frac A.mat z))+u*(J z+768))) = 0) :
    ∃ A ∈ s, A.triple.1 = A.triple.2.2 ∧ A.phase ≠ 1 ∧ u/(1-A.phase⁻¹) ∉ V.nonunits := by
  by_contra! hn
  obtain ⟨n,c,hc⟩ := Normalizable.prod V s (fun A hA => normalize_factor V hN A hu hne (hn A hA))
  have hf' : c * (∏ A ∈ s, factor u A z) = 0 := by unfold factor;rw [hf,mul_zero]
  have hi := hc.mem hN (hm c) (by simp [V.mem_nonunits_iff_or,V.one_mem]) hz hf'
  exact hx (V.toSubring.add_mem hi (natCast_mem V.toSubring 768))

/-- Let the positive integer `p` be a nonunit in `V`. Distinct modular
values on a positive-determinant correspondence satisfy
`v(y-x) ≤ v(p*x)` when `v(x)<0`, in additive valuation notation. -/
theorem correspondence_relative_gap (hp : (p:ℂ) ∈ V.nonunits) (hp0 : p ≠ 0) (hN : 0 < N)
    (h : Correspondence N x y) (hne : x ≠ y) (hx : x ∉ V) :
    (y-x)/((p:ℂ)*x) ∉ V.nonunits := by
  intro hb
  let b := (y-x)/((p:ℂ)*x)
  have hx0 : x ≠ 0 := fun he => hx (he ▸ V.zero_mem)
  have hp' : (p:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp0
  have hpx : (p:ℂ)*b*x = y-x := by unfold b; field_simp
  have hpb : (p:ℂ)*b ≠ 0 := by
    intro he
    rw [he,zero_mul] at hpx
    exact hne (sub_eq_zero.mp hpx.symm).symm
  obtain ⟨z,hz,hx',A,hA,hy'⟩ := h
  have he : J z + ((p:ℂ)*b)*(J z + 768) = J (frac A z) := by
    rw [hx',hpx,←hx',←hy']
    ring
  have hf : (∏ B : Rep N, factor ((p:ℂ)*b) B z) = 0 := by
    rw [product_eq,he,Node.product_vanishes hN hz A hA]
  obtain ⟨B,_,_,hs,hn⟩ := phase_obstruction V hN Finset.univ
    (mul_nonunit V (V.nonunits_subset hp) hb) hpb (modular_product hN _) hz (hx' ▸ hx) hf
  have hw : (B.phase⁻¹)^B.triple.2.2 = 1 := by rw [inv_pow,HeckeLocal.phase_pow hN,inv_one]
  have hi := HeckeLocal.root_quotient_mem hp (Nat.zero_lt_of_lt (B.triple_prop hN).2)
    hw (fun h => hs (inv_eq_one.mp h))
  apply hn
  rw [mul_div_right_comm]
  exact mul_nonunit V hi hb

/-- At a pole the relative separation of distinct invariants
divides the stated determinant. This does not require minimality. -/
theorem determinant_gap (hN : 0 < N) (h : Correspondence N x y) (hne : x ≠ y) (hx : x ∉ V) :
    (N:ℂ)/((y-x)/x) ∈ V := by
  have hx0 : x ≠ 0 := fun he => hx (he ▸ V.zero_mem)
  let u := (y-x)/x
  have h₀ : u ≠ 0 := div_ne_zero (sub_ne_zero.mpr hne.symm) hx0
  by_cases hu : u ∈ V.nonunits
  swap
  · rw [V.mem_nonunits_iff_or,not_or,not_not] at hu
    rw [div_eq_mul_inv]
    exact V.toSubring.mul_mem (natCast_mem _ _) hu.2
  obtain ⟨z,hz,hx',A,hA,hy'⟩ := h
  have he : J z+u*(J z+768) = J (frac A z) := by
    rw [hx',show u*x = y-x from div_mul_cancel₀ _ hx0,←hx',←hy']
    ring
  have hf : (∏ B : Rep N, factor u B z) = 0 := by
    rw [product_eq,he,Node.product_vanishes hN hz A hA]
  obtain ⟨B,_,_,hs,hn⟩ := phase_obstruction V hN Finset.univ hu h₀ (modular_product hN _) hz (hx' ▸ hx) hf
  let ζ := B.phase⁻¹
  have he : ζ^N = 1 := by
    have hw : ζ^B.triple.2.2 = 1 := by unfold ζ;rw [inv_pow,HeckeLocal.phase_pow hN,inv_one]
    have hm : B.triple.2.2*B.triple.1 = N := (mul_comm ..).trans (B.triple_prop hN).1
    exact (congrArg (ζ^·) hm.symm).trans (by rw [pow_mul,hw,one_pow])
  have hd : ζ ≠ 1 := fun h => hs (inv_eq_one.mp h)
  have : IsIntegrallyClosedIn V.toSubring ℂ := inferInstanceAs (IsIntegrallyClosedIn V ℂ)
  have hg : ζ ∈ V := Subring.isIntegrallyClosedIn_iff.mp inferInstance (root_integral hN he).tower_top
  have hv : (N:ℂ)/(1-ζ) ∈ V := by
    have hi : ∑ i ∈ Finset.range N, (1-ζ^i) = (N:ℂ) := by
      rw [Finset.sum_sub_distrib,geom_sum_eq hd,he]
      simp
    rw [←hi,Finset.sum_div]
    refine V.toSubring.sum_mem fun i _ => ?_
    rw [←neg_sub (ζ^i),←neg_sub ζ,neg_div_neg_eq,←geom_sum_eq hd]
    exact V.toSubring.sum_mem fun j _ => V.toSubring.pow_mem hg _
  rw [V.mem_nonunits_iff_or,not_or,not_not,inv_div] at hn
  rw [show (N:ℂ)/((y-x)/x) = ((N:ℂ)/(1-ζ))*((1-ζ)/u) by
    rw [div_mul_div_cancel₀ (sub_ne_zero.mpr hd.symm)]]
  exact V.toSubring.mul_mem hv hn.2

theorem periodMatch_relative_gap (hp : (p:ℂ) ∈ V.nonunits) (hp0 : p ≠ 0)
    (hx : x ∉ twice) (hy : y ∉ twice) (h : PeriodMatch x y)
    (hne : jInvariant x ≠ jInvariant y) (hi : jInvariant x ∉ V) :
    (jInvariant y-jInvariant x)/((p:ℂ)*jInvariant x) ∉ V.nonunits := by
  obtain ⟨N,hN,he⟩ := (IsogenyHeight.periodMatch_iff_correspondence hx hy).mp h
  exact correspondence_relative_gap V hp hp0 hN he hne hi

end
end ZilberPink.Legendre.ModularValuation
