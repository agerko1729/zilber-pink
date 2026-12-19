import ZilberPink.ClusterPower
import ZilberPink.RamifiedDatum

/-!
# Clusters over arbitrary coefficient fields

Neither the generator of the field nor the
prime of its ring of integers is bounded.
The size of the cluster can be arbitrarily large.
-/

namespace ZilberPink.Precision.LineApprox.LocalPacket.Cluster

open Polynomial
noncomputable section
open scoped NumberField

open Separation Filter

structure ConjugateSet (E : CoeffField) (m N : ℕ) (S : Finset ℂ) : Prop where
  pos : 0 < N
  count : N ≤ S.card
  field : ∀ z ∈ S, ∃ (J : CoeffField) (_ : NumberField J), E ≤ J ∧ z ∈ J ∧
    Module.finrank ℚ J ≤ Module.finrank ℚ E * m * N
  orbit : ∀ z ∈ S, ∀ y ∈ S, ∃ τ : ℂ ≃+* ℂ, (∀ a : E, τ (a:ℂ) = a) ∧ τ z = y

variable {m : ℕ} {t : ℂ} {r D : ℝ}

theorem Data.exists_cluster (h : Data m t r (Real.exp D)) (T : Plane.Datum) :
    ∀ᶠ N : ℕ in atTop, ∃ S : Finset ℂ, ConjugateSet T.E (m+2) N S ∧
      ∀ z ∈ S, ‖z-t‖ < r ∧ Source T.P T.k ((m+2)*N) z (N*(17*D)) := by
  let A := Real.exp D
  let φ := Plane.base T.E
  obtain ⟨c,hc,hc'⟩ := exists_local_generator T.P T.prime T.pos.ne' T.mem
  obtain ⟨J,hJ,hJ'⟩ := exists_I T.gaussian
  have hv := tendsto_pow_atTop_atTop_of_one_lt (by linarith [h.2.2.1.large] : 1 < Real.exp D)
  have he : ∀ᶠ N : ℕ in atTop, ∀ σ : T.E →+* ℂ, ‖coeffMap σ c‖ ≤ A^N :=
    eventually_all.mpr fun σ => hv.eventually (eventually_ge_atTop _)
  filter_upwards [he,hv.eventually (eventually_ge_atTop (2*(T.k:ℝ)^2)),
    eventually_gt_atTop 0] with N he hk hn
  let M := (m+2)*N
  obtain ⟨q,hq,hband,hb⟩ := h.measured φ hJ' hn T.pos hk hJ (he (algebraMap T.E ℂ)) he
  let f := perturb M c T.k q
  have hM : 2 ≤ M := (show 2 ≤ m+2 by omega).trans (Nat.le_mul_of_pos_right _ hn)
  have hi : Irreducible (embed f) := by
    simpa [embed,f] using perturb_irreducible hq T.prime hM hc hc' T.mem (ramified_pow T.P (n:=1) zero_lt_one)
  have hm : (view (embed f)).Monic := ((perturb_monic hq).map _).map _
  have hB : Band (view (embed f)) t r (A^12) N := by rw [Plane.view_embed]; exact hband
  obtain ⟨S,hs,hs'⟩ := count h.1 hm hi.separable.map (pow_pos (Real.exp_pos _) _) hB
  have hD : (Real.exp D^N)^17 = Real.exp (N*(17*D)) := by
    rw [← Real.exp_nat_mul,← Real.exp_nat_mul]
    congr 1
    ring
  have H (z : ℂ) (hz : z ∈ S) : Source T.P T.k M z (N*(17*D)) :=
    ⟨c,q,hc,hc',hq,hD ▸ hb,(hs' z hz).1⟩
  refine ⟨S,⟨hn,hs,?_,fun z hz y hy => aut_root hi (hs' z hz).1 (hs' y hy).1⟩,
    fun z hz => ⟨(hs' z hz).2,H z hz⟩⟩
  intro z hz
  rw [mul_assoc]
  exact (H z hz).field

end
end ZilberPink.Precision.LineApprox.LocalPacket.Cluster
