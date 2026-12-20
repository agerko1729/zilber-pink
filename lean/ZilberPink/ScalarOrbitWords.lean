import ZilberPink.WeilResidueTests
import ZilberPink.YAReduction

/-! Short words control normalized scalar differences even across different depths. -/

namespace ZilberPink.ScalarOrbit

open Set Filter Function Arithmetic Trace
open scoped Topology
noncomputable section

variable {r : ℕ} {G Γ Y : Type} [Group G] [Group Γ] [Group Y] [TopologicalSpace Y]

abbrev Rep (Y : Type) [Group Y] (r : ℕ) := Y →* Matrix (Fin r) (Fin r) ℤ_[2]

theorem scaled_iff (n k : ℕ) (x y : ℤ_[2]) :
    red (n+k) (2^n * x) = red (n+k) (2^n * y) ↔ red k x = red k y := by
  rw [←sub_eq_zero,←map_sub,red_zero_iff,←mul_sub,pow_add,
    ←sub_eq_zero (a := red k x),←map_sub,red_zero_iff]
  exact mul_dvd_mul_iff_left (pow_ne_zero _ two_ne_zero)

/-- An arbitrary integral linear combination of four traces. -/
theorem pair_test {S : Set G} (hg : Submonoid.closure S = ⊤)
    (a b c d : Rep G r) (u v : ℤ_[2]) (m : ℕ)
    (he : ∀ w ∈ Energy.tests S (4*r^2),
      red m (u * ((a w).trace - (b w).trace)) = red m (v * ((c w).trace - (d w).trace))) (w : G) :
    red m (u * ((a w).trace - (b w).trace)) = red m (v * ((c w).trace - (d w).trace)) := by
  let A := Matrix (Fin r) (Fin r) ℤ_[2]
  let T := (A × A) × (A × A)
  let ρ : G →* T := (a.prod b).prod (c.prod d)
  have hf : Module.finrank ℤ_[2] T = 4*r^2 := by
    unfold T A
    rw [Module.finrank_prod,Module.finrank_prod,Module.finrank_matrix]
    simp only [Fintype.card_fin,Module.finrank_self,mul_one]
    ring
  let f : T →ₗ[ℤ_[2]] ℤ_[2] :=
    { toFun := fun t => u * (t.1.1.trace - t.1.2.trace) - v * (t.2.1.trace - t.2.2.trace)
      map_add' := by
        intro x y
        change u * ((x.1.1 + y.1.1).trace - (x.1.2 + y.1.2).trace) -
          v * ((x.2.1 + y.2.1).trace - (x.2.2 + y.2.2).trace) = _
        simp only [T,A] at x y ⊢
        simp only [Matrix.trace_add]
        ring
      map_smul' := by
        intro s x
        change u * ((s • x.1.1).trace - (s • x.1.2).trace) -
          v * ((s • x.2.1).trace - (s • x.2.2).trace) = s * _
        simp only [T,A] at x ⊢
        simp only [Matrix.trace_smul,smul_eq_mul]
        ring }
  have hh : Submodule.span ℤ_[2] (ρ '' Energy.tests S (4*r^2)) ≤
      Submodule.comap f (RingHom.ker (red m)) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨t,ht,rfl⟩
    change red m (u * ((a t).trace - (b t).trace) - v * ((c t).trace - (d t).trace)) = 0
    rw [map_sub,he t ht,sub_self]
  rw [←hf] at hh
  have H := hh (ShortWords.mem_span_tests ρ hg w)
  change red m (u * ((a w).trace - (b w).trace) - v * ((c w).trace - (d w).trace)) = 0 at H
  rwa [map_sub,sub_eq_zero] at H

theorem normalized_test {S : Set G} (hg : Submonoid.closure S = ⊤)
    {a b c d : Rep G r} {f g : G → ℤ_[2]} {n p m : ℕ}
    (hf : ∀ w, 2^n * f w = (a w).trace - (b w).trace)
    (hh : ∀ w, 2^p * g w = (c w).trace - (d w).trace)
    (he : ∀ w ∈ Energy.tests S (4*r^2), red m (f w) = red m (g w)) (w : G) :
    red m (f w) = red m (g w) := by
  have h (t : G) : red m (f t) = red m (g t) ↔
      red (n+p+m) (2^p * ((a t).trace - (b t).trace)) =
        red (n+p+m) (2^n * ((c t).trace - (d t).trace)) := by
    rw [←hf,←hh,←mul_assoc,←mul_assoc,mul_comm (2^p : ℤ_[2]),←pow_add]
    exact (scaled_iff _ _ _ _).symm
  exact (h w).mpr (pair_test hg a b c d _ _ _ (fun t ht => (h t).mp (he t ht)) w)

end
end ZilberPink.ScalarOrbit
