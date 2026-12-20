import ZilberPink.SpinJetIdentities
import ZilberPink.PlaneVariationTensor

/-!
# Varying a flat bilinear operation

A fundamental matrix intertwines a constant operation
with regular coefficients. Jets computed at one ordinary
point determine the first variation of this identity as
an analytic germ, independently of the chosen center.
-/

namespace ZilberPink.Fuchsian.SpinSquare.Permuted

open Set Matrix Coordinates Filter Infinitesimal PlaneVariation
open scoped Topology Matrix.Norms.Frobenius
noncomputable section
variable {r : ℕ} {P : Finset ℂ} {δ : ArithmeticDerivation} {x : ℂ}

abbrev StructureMatrices (r : ℕ) := Fin r → ℂ → Mat r

def operation (b : StructureMatrices r) (t : ℂ) : Operation r where
  toFun v := ∑ i, v i • b i t
  map_add' _ _ := by simp only [Pi.add_apply,add_smul,Finset.sum_add_distrib]
  map_smul' _ _ := by simp only [Pi.smul_apply,smul_eq_mul,Finset.smul_sum,smul_smul,RingHom.id_apply]

def Preserves (J : Operation r) (b : StructureMatrices r) (F : ℂ → Mat r) (t : ℂ) :=
  ∀ v, F t * J v = operation b t ((F t).mulVec v) * F t

variable {F B : ℂ → Mat r} {J : Operation r} {b : StructureMatrices r}

private theorem operation_motion {n : ℕ} {U : ℂ → Mat r}
    (hb : ∀ i, Regular P (b i)) (hx : x ∉ P) (h : Motion δ n x F U) (i : Fin r) :
    Motion δ n x (fun t => operation b t ((F t).col i))
      (fun t => operation b t ((U t).col i) + operation (fun j => arithVel δ (b j)) t ((F t).col i)) := by
  intro j k
  have he := Drift.sum Finset.univ (fun l _ => (h l i).mul (Drift.regular (δ:=δ) (n:=n) (hb l) hx j k))
  change Drift δ n x (fun t => (∑ l, F t l i • b l t) j k)
    (fun t => ((∑ l, U t l i • b l t) + ∑ l, F t l i • arithVel δ (b l) t) j k)
  simpa only [Matrix.add_apply,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Finset.sum_add_distrib] using he

def Linearized (J : Operation r) (δ : ArithmeticDerivation) (b : StructureMatrices r) (t : ℂ) (T U : Mat r) :=
  ∀ i : Fin r, U * J (Pi.single i 1) + T * (J (Pi.single i 1)).map δ =
    (operation b t (U.col i) + operation (fun j => arithVel δ (b j)) t (T.col i)) * T + operation b t (T.col i) * U

theorem linearized_near (hb : ∀ i, Regular P (b i)) (hx : x ∉ P)
    (hf : ∀ᶠ t in 𝓝 x, Preserves J b F t) (h : Sample δ F B x) :
    ∀ᶠ t in 𝓝 x, Linearized J δ b t (F t) (transportJet F B (discrepancy δ F B x) t) := by
  apply eventually_all.mpr
  intro i
  let M := J (Pi.single i 1)
  have he : (fun t => F t * M) =ᶠ[𝓝 x] fun t => operation b t ((F t).col i) * F t := by
    filter_upwards [hf] with t ht
    simpa only [mulVec_single_one] using ht (Pi.single i 1)
  have hh (n : ℕ) : Motion δ n x (fun _ => M) (fun _ => M.map δ) := fun j k => Drift.const (M j k)
  have hl (n : ℕ) := (h.drift n).mul (hh n)
  have hr (n : ℕ) := (operation_motion hb hx (h.drift n) i).mul (h.drift n)
  have hk (j k : Fin r) := Drift.unique (fun n => hl n j k) (fun n => hr n j k)
    (he.mono fun _ hp => congrArg (fun X : Mat r => X j k) hp)
  exact (eventually_all.mpr (fun j => eventually_all.mpr (hk j))).mono fun _ ht => Matrix.ext ht

end
end ZilberPink.Fuchsian.SpinSquare.Permuted
