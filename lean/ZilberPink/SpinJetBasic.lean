import ZilberPink.HiggsScalarDerivation
import ZilberPink.DiskFlowFinite

/-!
# Truncated analytic jets under a field derivation

The center can move. Differentiation of a finite Taylor jet
includes the term coming from the velocity of that center.
-/

namespace ZilberPink.Fuchsian.SpinSquare

open Matrix Coordinates Set Function Filter
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

structure Drift (δ : ArithmeticDerivation) (n : ℕ) (x : ℂ) (f g : ℂ → ℂ) : Prop where
  left : AnalyticAt ℂ f x
  right : AnalyticAt ℂ g x
  jet : ∀ k < n, δ (iteratedDeriv k f x) = iteratedDeriv k g x + δ x * iteratedDeriv (k+1) f x

namespace Drift

variable {δ : ArithmeticDerivation} {x : ℂ} {n : ℕ} {f g u v : ℂ → ℂ}

theorem init (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g x) : Drift δ 0 x f g :=
  ⟨hf,hg,fun k hk => (Nat.not_lt_zero k hk).elim⟩

theorem mono (h : Drift δ n x f g) {k : ℕ} (hk : k ≤ n) : Drift δ k x f g :=
  ⟨h.left,h.right,fun i hi => h.jet i (hi.trans_le hk)⟩

theorem congr (h : Drift δ n x f g) (hu : f =ᶠ[𝓝 x] u) (hv : g =ᶠ[𝓝 x] v) : Drift δ n x u v := by
  refine ⟨h.left.congr hu,h.right.congr hv,fun k hk => ?_⟩
  rw [←hu.iteratedDeriv_eq,←hv.iteratedDeriv_eq,←hu.iteratedDeriv_eq]
  exact h.jet k hk

theorem value (h : Drift δ (n+1) x f g) : δ (f x) = g x + δ x * deriv f x := by
  simpa only [zero_add,iteratedDeriv_zero,iteratedDeriv_one] using h.jet 0 (Nat.zero_lt_succ n)

theorem derivative (h : Drift δ (n+1) x f g) : Drift δ n x (deriv f) (deriv g) :=
  ⟨h.left.deriv,h.right.deriv,fun k hk => by
    simp only [←iteratedDeriv_succ'];exact h.jet (k+1) (Nat.succ_lt_succ hk)⟩

theorem succ (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g x)
    (he : δ (f x) = g x + δ x * deriv f x) (hd : Drift δ n x (deriv f) (deriv g)) :
    Drift δ (n+1) x f g := by
  refine ⟨hf,hg,fun k hk => ?_⟩
  cases k with
  | zero => simpa only [zero_add,iteratedDeriv_zero,iteratedDeriv_one] using he
  | succ k => simpa only [←iteratedDeriv_succ'] using hd.jet k (Nat.lt_of_succ_lt_succ hk)

theorem const (c : ℂ) : Drift δ n x (fun _ => c) (fun _ => δ c) := by
  refine ⟨analyticAt_const,analyticAt_const,fun k _ => ?_⟩
  cases k <;> simp [iteratedDeriv_const]

theorem zero : Drift δ n x (fun _ => 0) (fun _ => 0) := by simpa using const (δ:=δ) (n:=n) (x:=x) 0

theorem ident : Drift δ n x id (fun _ => 0) := by
  cases n with
  | zero => exact init analyticAt_id analyticAt_const
  | succ n =>
    refine succ analyticAt_id analyticAt_const (by simp) ?_
    exact (const 1).congr (.of_forall fun _ => by simp) (.of_forall fun _ => by simp)

theorem add (h : Drift δ n x f g) (h' : Drift δ n x u v) :
    Drift δ n x (fun t => f t + u t) (fun t => g t + v t) := by
  refine ⟨h.left.add h'.left,h.right.add h'.right,fun k hk => ?_⟩
  rw [iteratedDeriv_fun_add h.left.contDiffAt h'.left.contDiffAt,
    iteratedDeriv_fun_add h.right.contDiffAt h'.right.contDiffAt,
    iteratedDeriv_fun_add h.left.contDiffAt h'.left.contDiffAt,map_add,h.jet k hk,h'.jet k hk]
  ring

theorem sub (h : Drift δ n x f g) (h' : Drift δ n x u v) :
    Drift δ n x (fun t => f t - u t) (fun t => g t - v t) := by
  refine ⟨h.left.sub h'.left,h.right.sub h'.right,fun k hk => ?_⟩
  rw [iteratedDeriv_fun_sub h.left.contDiffAt h'.left.contDiffAt,
    iteratedDeriv_fun_sub h.right.contDiffAt h'.right.contDiffAt,
    iteratedDeriv_fun_sub h.left.contDiffAt h'.left.contDiffAt,map_sub,h.jet k hk,h'.jet k hk]
  ring

theorem unique (h : ∀ n, Drift δ n x f g) (h' : ∀ n, Drift δ n x u v)
    (he : f =ᶠ[𝓝 x] u) : g =ᶠ[𝓝 x] v := by
  have hn (n : ℕ) := ((h n).congr he .rfl).sub (h' n)
  have hz (k : ℕ) : iteratedDeriv k (fun t => g t - v t) x = 0 := by
    simpa using ((hn (k+1)).jet k (Nat.lt_succ_self k)).symm
  exact (FilteredLine.DifferentialTests.germ_zero (hn 0).right hz).mono fun _ h => sub_eq_zero.mp h

end Drift
end
end ZilberPink.Fuchsian.SpinSquare
