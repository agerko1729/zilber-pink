import ZilberPink.BBTLegendreTarget
import ZilberPink.CMInvariant
import ZilberPink.CompactCounts.Conjugates
import ZilberPink.CompactCounts.Cuts
import ZilberPink.HeckeExcessDense
import ZilberPink.LegendreDeltaNome
import ZilberPink.PeriodBounds.Forms

/-!
# Uniform equations for regular coordinates on a bounded chart

The values of the regular functions can be unbounded. Only the
normalized projective coordinates are bounded in the chosen chart.
-/

namespace ZilberPink.Coordinates.HorizontalDimension

open Set Filter TopologicalSpace MvPolynomial
open scoped Topology
open private ModelObj.cone_forms from ZilberPink.CompactCounts.Conjugates
noncomputable section

structure RatioChart (B : ModelObj) (k : ℕ) where
  j : Fin B.n
  num : Fin k → PrimeChart.Pol B.n
  den : Fin k → PrimeChart.Pol B.n

variable {B : ModelObj} {k : ℕ}

def RatioChart.valid (T : RatioChart B k) (f : Fin k → B.X → ℂ) (x : B.X) : Prop :=
  B.M.rep x T.j ≠ 0 ∧ ∀ᶠ y in 𝓝 x, ∀ i, eval (B.M.chart T.j y) (T.den i) ≠ 0 ∧
    f i y = eval (B.M.chart T.j y) (T.num i) / eval (B.M.chart T.j y) (T.den i)

theorem RatioChart.select (f : Fin k → B.X → ℂ) (hf : ∀ i, Scalar B (f i)) (L : Ultrafilter B.X) :
    ∃ T : RatioChart B k, ∀ᶠ x in (L : Filter B.X), T.valid f x ∧ ‖B.M.chart T.j x‖ ≤ 1 := by
  have hb : ∀ᶠ x in (L : Filter B.X), ∃ j, B.M.rep x j ≠ 0 ∧ ‖B.M.chart j x‖ ≤ 1 := by
    refine Eventually.of_forall fun x => ?_
    obtain ⟨i,hi⟩ := Segre.exists_nonzero (B.M.nonzero x)
    obtain ⟨j,_,hj⟩ := Finset.univ.exists_max_image (fun i => ‖B.M.rep x i‖) ⟨i,Finset.mem_univ _⟩
    have hp := (norm_pos_iff.mpr hi).trans_le (hj _ (Finset.mem_univ _))
    refine ⟨j,norm_pos_iff.mp hp,(pi_norm_le_iff_of_nonneg zero_le_one).mpr fun t => ?_⟩
    rw [ProjectiveModel.chart,norm_div,div_le_one hp]
    exact hj _ (Finset.mem_univ _)
  obtain ⟨j,hj⟩ := Ultrafilter.eventually_exists_iff.mp hb
  -- Take a Zariski limit inside this standard open.
  letI := B.M.noetherian
  obtain ⟨x,hx,hl⟩ := (NoetherianSpace.isCompact {x : B.X | B.M.rep x j ≠ 0}).ultrafilter_le_nhds L
    (le_principal_iff.mpr (hj.mono fun _ h => h.1))
  choose p q h using fun i => (hf i).ratio hx
  refine ⟨⟨j,p,q⟩,?_⟩
  filter_upwards [hj,(eventually_all.mpr h).eventually_nhds.filter_mono hl] with y hy he
  exact ⟨⟨hy.1,he⟩,hy.2⟩

theorem member_equations (Y : Subvariety B.X) :
    ∃ F D : Finset (PrimeChart.Pol B.n), ∀ j (v : Vec B.n),
      (∃ x ∈ (Y : Set B.X), B.M.rep x j ≠ 0 ∧ B.M.chart j x = v) ↔
      v j = 1 ∧ (∀ f ∈ F, eval v f = 0) ∧ ∃ p ∈ D, eval v p ≠ 0 := by
  classical
  obtain ⟨F,D,h⟩ := B.complex_chart_forms
  obtain ⟨C,hC,he⟩ := (B.M.closed_iff _).mp Y.isClosed
  obtain ⟨G,hG⟩ := ModelObj.cone_forms hC
  refine ⟨F ∪ G,D,fun j v => ?_⟩
  rw [he]
  constructor
  · rintro ⟨x,hx,hj,hv⟩
    obtain ⟨hv',hf,hd⟩ := (h j v).mp ⟨x,hj,hv⟩
    have hg := (hG v).mp (hv ▸ (B.M.cone_chart hj hC).mp hx)
    exact ⟨hv',fun p hp => (Finset.mem_union.mp hp).elim (hf p) (hg p),hd⟩
  rintro ⟨hv,hf,hd⟩
  obtain ⟨x,hj,hx⟩ := (h j v).mpr ⟨hv,fun p hp => hf p (Finset.mem_union_left _ hp),hd⟩
  have hg := (hG v).mpr (fun p hp => hf p (Finset.mem_union_right _ hp))
  exact ⟨x,(B.M.cone_chart hj hC).mpr (hx.symm ▸ hg),hj,hx⟩

end
end ZilberPink.Coordinates.HorizontalDimension

namespace ZilberPink.Legendre.HeckeExcess

open Coordinates TriangleCusp ModelObj Factors AffineLine HorizontalDimension

theorem modular_scalar (k : ℕ) (i : Fin k) : Scalar (power k) (fun x => jInvariant (parameters x i)) :=
  regular_jMap.comp (origin.slot_regular line k i)

end ZilberPink.Legendre.HeckeExcess

/-!
## A pole-free equation for the modular invariant

The denominator can vanish at the limiting nome zero. It is
nonzero for every period in the upper half-plane.
-/

namespace ZilberPink.Legendre.Delta
open Complex
noncomputable section

def jDen (q : ℂ) := q^2 * unit (q^2)^2
def jNum (q : ℂ) := 768 * jDen q + unit q * unit (-q)
  - 4096 * q^3 * unit (q^4) * (unit q - unit (-q))

theorem analytic_jRatio {q : ℂ} (hq : ‖q‖ < 1) : AnalyticAt ℂ jDen q ∧ AnalyticAt ℂ jNum q := by
  have h (k : ℕ) (hk : k ≠ 0) : AnalyticAt ℂ (fun q => unit (q^k)) q := by
    apply (analytic_unit ?_).comp (analyticAt_id.pow k)
    change ‖q^k‖ < 1
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hq hk
  have hd := (analyticAt_id.pow 2).mul ((h 2 (by decide)).pow 2)
  have hu := analytic_unit hq
  have hn : AnalyticAt ℂ (fun q => unit (-q)) q :=
    (analytic_unit (by simpa only [norm_neg] using hq)).comp analyticAt_id.neg
  exact ⟨hd, ((analyticAt_const.mul hd).add (hu.mul hn)).sub
    (((analyticAt_const.mul (analyticAt_id.pow 3)).mul (h 4 (by decide))).mul (hu.sub hn))⟩

theorem nome_jRatio {z : ℂ} (hz : 0 < z.im) :
    jDen (nome z) ≠ 0 ∧ J z + 768 = jNum (nome z) / jDen (nome z) := by
  have hd := disc_ne hz
  rw [disc_eq hz] at hd
  have hu := right_ne_zero_of_mul hd
  have hn := nome_ne z
  refine ⟨mul_ne_zero (pow_ne_zero _ hn) (pow_ne_zero _ hu), ?_⟩
  rw [J,h_eq hz,g_eq hz,g_eq (add_one_pos hz),nome_add_one,neg_sq]
  unfold jNum jDen
  field_simp
  ring

theorem nome_sum (z t : ℂ) : nome (z+t) = nome z * nome t := by
  simp only [nome,mul_add,exp_add]

theorem nome_abs (z : ℂ) : ‖nome z‖ = Real.exp (-Real.pi * z.im) := by
  simp [nome, Complex.norm_exp, mul_re, mul_im]

end
end ZilberPink.Legendre.Delta

/-!
## Translated period coordinates

Subtract an integral imaginary shift from each period and add it
to a second, initially conjugate, period. Two bounded parameters
record the shift in the quadratic equations and in the nome.
-/

namespace ZilberPink.Legendre.HeckeExcess.CuspBox
open Coordinates HorizontalDimension Filter Set Complex
open scoped Topology
noncomputable section

variable {b k : ℕ}

abbrev Space (b k : ℕ) := Vec b × (Vec k × Vec k) × (Vec k × Vec k)

def shift (n : Fin k → ℕ) : Vec k := fun i => I * n i

def controls (n : Fin k → ℕ) : Vec k × Vec k :=
  (fun i => (n i + 1 : ℂ)⁻¹, fun i => Delta.nome (shift n i))

def box (v : Vec b) (n : Fin k → ℕ) (z t : Vec k) : Space b k :=
  (v, (z - shift n, t + shift n), controls n)

def first (n : Fin k → ℕ) (P : Space b k) : Vec k := P.2.1.1 + shift n
def second (n : Fin k → ℕ) (P : Space b k) : Vec k := P.2.1.2 - shift n
def parameter (P : Space b k) : Vec (k+k) := Fin.append P.2.2.1 P.2.2.2

def witness (P : Space b k) : Vec (k+k) :=
  Fin.append (P.2.1.1 + P.2.1.2) fun i =>
    let a := P.2.2.1 i
    (a*P.2.1.1 i+I*(1-a))*(a*P.2.1.2 i-I*(1-a))

def nome (P : Space b k) (i : Fin k) := Delta.nome (P.2.1.1 i) * P.2.2.2 i

theorem param_eq {P Q : Space b k} (h : parameter P = parameter Q) : P.2.2 = Q.2.2 := by
  apply Prod.ext
  · exact funext fun i => by simpa only [parameter, Fin.append_left] using congrFun h (Fin.castAdd k i)
  exact funext fun i => by simpa only [parameter, Fin.append_right] using congrFun h (Fin.natAdd k i)

theorem rebox {P : Space b k} {n : Fin k → ℕ} (h : P.2.2 = controls n) :
    box P.1 n (first n P) (second n P) = P := by
  simp [box,first,second,←h]

theorem nome_eq {P : Space b k} {n : Fin k → ℕ} (h : P.2.2 = controls n) (i : Fin k) :
    nome P i = Delta.nome (first n P i) := by
  rw [first,Pi.add_apply,Delta.nome_sum,nome,h]
  rfl

theorem witness_eq (v : Vec b) (n : Fin k → ℕ) (z t : Vec k) :
    witness (box v n z t) = Fin.append (z+t) (fun i => z i * t i / (n i + 1 : ℂ)^2) := by
  unfold witness box
  congr 1
  · change z - shift n + (t + shift n) = z+t
    abel
  funext i
  have h : (n i + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (n i)
  simp only [controls,shift,Pi.sub_apply,Pi.add_apply]
  field_simp
  ring

theorem vieta {P : Space b k} {n : Fin k → ℕ} (h : P.2.2 = controls n) (i : Fin k) :
    first n P i + second n P i = witness P (Fin.castAdd k i) ∧
    first n P i * second n P i = (n i + 1 : ℂ)^2 * witness P (Fin.natAdd k i) := by
  have he := witness_eq P.1 n (first n P) (second n P)
  rw [rebox h] at he
  rw [he, Fin.append_left, Fin.append_right]
  have hn : (n i + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (n i)
  exact ⟨rfl, (mul_div_cancel₀ _ (pow_ne_zero _ hn)).symm⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {x : E} {P : E → Space b k}

private theorem analytic_append {v w : E → Vec k} (hv : AnalyticAt ℂ v x) (hw : AnalyticAt ℂ w x) :
    AnalyticAt ℂ (fun u => Fin.append (v u) (w u)) x := by
  apply analyticAt_pi_iff.mpr
  intro i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · simpa only [Fin.append_left] using analyticAt_pi_iff.mp hv i
  simpa only [Fin.append_right] using analyticAt_pi_iff.mp hw i

theorem analytic_first (n : Fin k → ℕ) (h : AnalyticAt ℂ P x) : AnalyticAt ℂ (first n ∘ P) x :=
  ((analyticAt_fst.comp (analyticAt_fst.comp (analyticAt_snd.comp h))).add analyticAt_const)

theorem analytic_second (n : Fin k → ℕ) (h : AnalyticAt ℂ P x) : AnalyticAt ℂ (second n ∘ P) x :=
  ((analyticAt_snd.comp (analyticAt_fst.comp (analyticAt_snd.comp h))).sub analyticAt_const)

theorem analytic_parameter (h : AnalyticAt ℂ P x) : AnalyticAt ℂ (parameter ∘ P) x :=
  analytic_append (analyticAt_fst.comp (analyticAt_snd.comp (analyticAt_snd.comp h)))
    (analyticAt_snd.comp (analyticAt_snd.comp (analyticAt_snd.comp h)))

theorem analytic_witness (h : AnalyticAt ℂ P x) : AnalyticAt ℂ (witness ∘ P) x := by
  have hz := analyticAt_fst.comp (analyticAt_fst.comp (analyticAt_snd.comp h))
  have ht := analyticAt_snd.comp (analyticAt_fst.comp (analyticAt_snd.comp h))
  unfold Function.comp witness
  refine analytic_append (hz.add ht) ?_
  apply analyticAt_pi_iff.mpr
  intro i
  have ha := analyticAt_pi_iff.mp (analyticAt_fst.comp (analyticAt_snd.comp (analyticAt_snd.comp h))) i
  have hu : AnalyticAt ℂ (fun t => I * (1 - (P t).2.2.1 i)) x := analyticAt_const.mul (analyticAt_const.sub ha)
  exact ((ha.mul (analyticAt_pi_iff.mp hz i)).add hu).mul ((ha.mul (analyticAt_pi_iff.mp ht i)).sub hu)

theorem analytic_nome (h : AnalyticAt ℂ P x) (i : Fin k) : AnalyticAt ℂ (fun t => nome (P t) i) x := by
  have hz := analyticAt_pi_iff.mp (analyticAt_fst.comp (analyticAt_fst.comp (analyticAt_snd.comp h))) i
  have ht := analyticAt_pi_iff.mp (analyticAt_snd.comp (analyticAt_snd.comp (analyticAt_snd.comp h))) i
  exact ((Delta.analytic_nome _).comp hz).mul ht

theorem analytic_box (n : Fin k → ℕ) (v : Vec b × Vec k × Vec k) :
    AnalyticAt ℂ (fun x : Vec b × Vec k × Vec k => box x.1 n x.2.1 x.2.2) v :=
  analyticAt_fst.prod ((((analyticAt_fst.comp analyticAt_snd).sub analyticAt_const).prod
    ((analyticAt_snd.comp analyticAt_snd).add analyticAt_const)).prod analyticAt_const)

end
end ZilberPink.Legendre.HeckeExcess.CuspBox
