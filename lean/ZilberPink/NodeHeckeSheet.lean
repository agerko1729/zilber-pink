import ZilberPink.NodeHeckeEisenstein
import ZilberPink.CMHeckeProduct
import ZilberPink.CMLaurent

/-!
# Integral expansions on a triangular sheet
-/

namespace ZilberPink.Legendre.CM.Node

open Function Set Filter
open scoped Topology
noncomputable section

variable {N : ℕ} {F : ℂ → ℂ}

structure Sheet (N : ℕ) (F : ℂ → ℂ) where
  pos : 0 < N
  upper : ∀ z : ℂ, 0 < z.im → 0 < (F z).im
  k : ℕ
  kp : 0 < k
  u : ℂ
  ne : u ≠ 0
  int : u ∈ O
  inv : u⁻¹ ∈ O
  nome : ∀ z, Delta.nome (F z) = u * Q N z ^ k

def idSheet (hN : 0 < N) : Sheet N id :=
  ⟨hN,fun _ h => h,N,hN,1,one_ne_zero,O.one_mem,by simp,fun z => by rw [id_eq,one_mul,Delta.Q_pow hN]⟩

def repSheet (hN : 0 < N) (A : Rep N) : Sheet N (frac A.mat) := by
  let a := A.triple.1
  let b := A.triple.2.1
  let d := A.triple.2.2
  have he : a*d = N := (A.triple_prop hN).1
  have ha : 0 < a := Nat.pos_of_ne_zero (fun h => by simp [h] at he; omega)
  have hd : 0 < d := Nat.pos_of_ne_zero (fun h => by simp [h] at he; omega)
  have hu : (Q d 1 ^ b)^(2*d) = 1 := by rw [pow_right_comm,(Q_root hd).pow_eq_one,one_pow]
  refine ⟨hN,fun _ hz => frac_pos (A.det_pos hN) hz,a*a,mul_pos ha ha,Q d 1 ^ b,pow_ne_zero _ (Q_ne _ _),
    root_integral (by omega) hu,root_integral (n:=2*d) (by omega) (by rw [inv_pow,hu,inv_one]),?_⟩
  intro z
  have hf : frac A.mat z = Delta.triangle a b d z := by
    obtain ⟨h₁,h₂,h₃⟩ := A.entries hN
    simp [Delta.triangle,a,b,d,frac,row,A.low,← h₁,← h₂,← h₃]
  rw [hf,Delta.nome_triangle ha b hd,he]

namespace Sheet

variable (S : Sheet N F)
include S

theorem q_sheet (z : ℂ) : q (F z) = S.u^2 * Q N z ^ (S.k*2) := by
  rw [q,S.nome,mul_pow,pow_mul]

theorem q_sheet_limit : Tendsto (q ∘ F) cusp (𝓝 0) := by
  have hp : 0 < S.k*2 := mul_pos S.kp (by decide)
  simpa only [comp_def,S.q_sheet,zero_pow hp.ne',mul_zero] using ((Q_limit S.pos).pow (S.k*2)).const_mul (S.u^2)

theorem laurent_J : Laurent N (fun z => Delta.J (F z)) :=
  (Delta.term_comp S.pos S.kp S.ne S.int S.inv S.upper S.nome).laurent

theorem series_correction : Expansion cusp (Q N) (fun z => (eisen (F z) - 1)/7) := by
  have ht : Tendsto (q ∘ F) cusp (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨S.q_sheet_limit,.of_forall fun z => q_ne _⟩
  let g := fun z => S.u^2 * Q N z ^ (S.k*2-1)
  have hg : Expansion cusp (Q N) g :=
    (Expansion.const (O.pow_mem S.int 2)).mul ((Expansion.parameter (Q_limit S.pos) (.of_forall (Q_ne N))).pow _)
  have he (z : ℂ) : id ((q ∘ F) z) = Q N z * g z ∧ id ((q ∘ F) z) ≠ 0 := by
    refine ⟨?_,q_ne _⟩
    have hp := S.kp
    simp only [id_eq,comp_apply,g,S.q_sheet,mul_left_comm (Q N z),← pow_succ',show S.k*2-1+1=S.k*2 by omega]
  refine (correction_series.comp ht hg (.of_forall he)).congr' ?_
  filter_upwards [cusp_pos] with z hz
  simp only [comp_apply,correction,eisen_eq (S.upper z hz)]

theorem series_eisen : Expansion cusp (Q N) (fun z => eisen (F z)) := by
  refine ((Expansion.const O.one_mem).add ((Expansion.const (O.natCast_mem 7)).mul S.series_correction)).congr' ?_
  exact .of_forall fun z => by norm_num; ring

theorem eisen_limit : Tendsto (fun z => eisen (F z)) cusp (𝓝 1) := by
  rw [← eisenQ_zero]
  refine (eisenQ_analytic.continuousAt.tendsto.comp S.q_sheet_limit).congr' ?_
  exact cusp_pos.mono fun z hz => (eisen_eq (S.upper z hz)).symm

theorem series_inv : Expansion cusp (Q N) (fun z => (eisen (F z))⁻¹) :=
  S.series_eisen.inv S.eisen_limit one_ne_zero (by simp)

theorem disc_limit : Tendsto (fun z => disc (F z) / Q N z ^ (S.k*2)) cusp (𝓝 (S.u^2)) := by
  have h := (unit_analytic.continuousAt.tendsto.comp S.q_sheet_limit).const_mul (S.u^2)
  rw [unit_zero,mul_one] at h
  refine h.congr' (cusp_pos.mono fun z hz => ?_)
  change S.u^2 * unit (q (F z)) = disc (F z) / _
  rw [disc_eq (S.upper z hz)]
  rw [S.q_sheet,mul_right_comm (S.u^2),mul_div_cancel_right₀ _ (pow_ne_zero _ (Q_ne _ _))]

end Sheet

end
end ZilberPink.Legendre.CM.Node
