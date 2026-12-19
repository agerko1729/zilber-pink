import ZilberPink.PacketCurveTest

/-!
# Monic equations for the linear tests

The coordinates are integral over the polynomial
ring in the ring of all functions on the disk.
Connectedness and analyticity select one factor.
-/

namespace ZilberPink.Precision.LineApprox.LocalPacket.Cluster.Curve

open Separation Coordinates Polynomial
noncomputable section
open scoped NumberField
open CycloSpecialization (atValue)

variable {E : CoeffField} {n : ℕ} {U : Set ℂ} {ψ : ℂ → Vec n}

variable {ι : Type*}

theorem monic_test {t : ι → ℂ} {v : ι → Vec n}
    (h : ∀ i, ∃ F : Polynomial (Polynomial E), F.Monic ∧ ∀ s, (atValue F (t s)).eval (v s i) = 0)
    (b : ℕ) : ∃ F : Polynomial (Polynomial E), F.Monic ∧ ∀ s, (atValue F (t s)).eval (test (v s) b) = 0 := by
  let φ : Polynomial E →+* (ι → ℂ) := Pi.ringHom (fun s => eval₂RingHom (algebraMap E ℂ) (t s))
  letI : Algebra (Polynomial E) (ι → ℂ) := φ.toAlgebra
  have he (g : ι → ℂ) (F : Polynomial (Polynomial E)) :
      aeval g F = 0 ↔ ∀ s, (atValue F (t s)).eval (g s) = 0 := by
    have ht (s : ι) : aeval g F s = (atValue F (t s)).eval (g s) := by
      rw [aeval_def,atValue,eval_map,eval₂_eq_sum_range,eval₂_eq_sum_range,Finset.sum_apply]
      rfl
    exact ⟨fun h s => (ht s).symm.trans (congrFun h s),fun h => funext fun s => (ht s).trans (h s)⟩
  have hi (i : Fin n) : IsIntegral (Polynomial E) (fun s => v s i) := by
    obtain ⟨F,hf,hf'⟩ := h i
    exact ⟨F,hf,(he _ _).mpr hf'⟩
  have hb : IsIntegral (Polynomial E) (b : ι → ℂ) := by
    rw [← map_natCast (algebraMap (Polynomial E) (ι → ℂ))]
    exact isIntegral_algebraMap
  let f := fun s => test (v s) b
  have hf : IsIntegral (Polynomial E) f := by
    have hh : f = ∑ i : Fin n, (fun s => v s i) * (b : ι → ℂ)^i.val := by
      ext s
      simp [f,test]
    rw [hh]
    exact IsIntegral.sum _ fun i _ => (hi i).mul (hb.pow _)
  obtain ⟨F,hF,hF'⟩ := hf
  exact ⟨F,hF,(he _ _).mp hF'⟩

theorem exists_test_relation (h : ∀ i, ∃ F : Polynomial (Polynomial E),
    F.Monic ∧ relation U (fun t => ψ t i) F) (b : ℕ) :
    ∃ F : Polynomial (Polynomial E), F.Monic ∧ relation U (fun t => test (ψ t) b) F := by
  have ht (i : Fin n) : ∃ F : Polynomial (Polynomial E), F.Monic ∧
      ∀ s : U, (atValue F s.val).eval (ψ s.val i) = 0 := by
    obtain ⟨F,hf,he⟩ := h i
    exact ⟨F,hf,fun s => he s.val s.property⟩
  obtain ⟨F,hf,he⟩ := monic_test ht b
  exact ⟨F,hf,fun s hs => he ⟨s,hs⟩⟩

theorem exists_test_cover (ho : IsOpen U) (hc : IsPreconnected U) (hne : U.Nonempty)
    (ha : ∀ i, AnalyticOnNhd ℂ (fun t => ψ t i) U)
    (h : ∀ i, ∃ F : Polynomial (Polynomial E), F.Monic ∧ relation U (fun t => ψ t i) F) (b : ℕ) :
    ∃ F : Polynomial (Polynomial E), CycloSpecialization.Cover F ∧ relation U (fun t => test (ψ t) b) F :=
  exists_cover ho hc hne (fun x hx => Finset.analyticAt_fun_sum _ fun i _ =>
    (ha i x hx).mul analyticAt_const) (exists_test_relation h b)

end
end ZilberPink.Precision.LineApprox.LocalPacket.Cluster.Curve
