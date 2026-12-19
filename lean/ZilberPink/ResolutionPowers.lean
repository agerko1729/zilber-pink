import ZilberPink.ResolutionMany
import ZilberPink.DivisorGeometryCube

/-!
# Clearing the denominators of monomial weights
-/

namespace ZilberPink.ComplexGerms.Resolution

open Set Function Filter Coordinates
open scoped Topology
noncomputable section

open PuncturedCube

variable {d N : ℕ} {F : Filter (Vec d)}

def Chart.power (C : Chart d F 0) (hN : 0 < N) : Chart d F 0 where
  g := C.g ∘ PuncturedCube.power N
  analytic := C.analytic.comp_of_eq (analyticAt_power _ _) (funext fun _ => zero_pow hN.ne')
  center := (congrArg C.g (funext fun _ => zero_pow hN.ne')).trans C.center
  lifts := by rw [← map_map,map_nhds_power hN]; exact C.lifts

theorem mon_power (a : Ex d) (x : Vec d) (N : ℕ) : mon a (power N x) = mon (N • a) x := by
  simp only [mon,power,Pi.smul_apply,nsmul_eq_mul,Nat.cast_id,pow_mul]

theorem Form.power_input {a : Ex d} {f : Vec d → ℂ} (h : Form a f) (hN : 0 < N) :
    Form (N • a) (f ∘ power N) := by
  obtain ⟨u,hu,h₀,he⟩ := h
  have hz : power N (0 : Vec d) = 0 := funext fun _ => zero_pow hN.ne'
  refine ⟨u ∘ power N,hu.comp_of_eq (analyticAt_power _ _) hz,by simpa [hz] using h₀,?_⟩
  have ht : Tendsto (power N) (𝓝 (0 : Vec d)) (𝓝 0) := (map_nhds_power hN).le
  filter_upwards [ht.eventually he] with x hx
  rw [comp_apply,hx,mon_power,comp_apply]

theorem Normal.power_input {f : Vec d → ℂ} (h : Normal f) (hN : 0 < N) : Normal (f ∘ power N) :=
  ⟨_,h.choose_spec.power_input hN⟩

theorem Form.split {a b : Ex d} {f : Vec d → ℂ} (h : Form b f) (k : ℕ) (h₁ : k • a ≤ b) :
    ∃ g : Vec d → ℂ, AnalyticAt ℂ g 0 ∧ (k • a = b → g 0 ≠ 0) ∧
      ∀ᶠ x in 𝓝 0, f x = mon a x ^ k * g x := by
  obtain ⟨u,hu,h₀,he⟩ := h
  let c := b - k • a
  have hc : b = k • a + c := funext fun i => (Nat.add_sub_of_le (h₁ i)).symm
  refine ⟨fun x => mon c x * u x,(analytic_mon c 0).fun_mul hu,fun h => ?_,?_⟩
  · have hc' : c = 0 := by ext i; simp [c,h]
    simpa [hc'] using h₀
  filter_upwards [he] with x hx
  rw [hx,hc,mon_add,mon_pow,mul_assoc]

theorem weighted_divide {ι : Type} [Finite ι] [Nonempty ι] {q : ι → Vec d → ℂ}
    (w k : ι → ℕ) (hN : 0 < N) (hk : ∀ i, w i * k i = N)
    (hq : ∀ i, Normal (q i))
    (hc : ∀ i j, Simple (fun x => q i x ^ k i - q j x ^ k j)) :
    ∃ (a : Ex d) (g : ι → Vec d → ℂ),
      (∀ i, AnalyticAt ℂ (g i) 0) ∧ (∃ i, g i 0 ≠ 0) ∧
      ∀ i, ∀ᶠ x in 𝓝 0, q i (power N x) = mon a x ^ w i * g i x := by
  choose b hb using hq
  obtain ⟨j,hj⟩ := minimal_exp (fun i => k i • b i)
    (fun i j => ((hb i).pow _).comparable ((hb j).pow _) (hc i j))
  let a := k j • b j
  have he (i) : w i • k i • b i = N • b i := by rw [smul_smul,hk]
  have hl (i) : w i • a ≤ N • b i := by
    rw [← he i]
    exact nsmul_le_nsmul_right (hj i) _
  choose g hg h₀ h using fun i => ((hb i).power_input hN).split (w i) (hl i)
  exact ⟨a,g,hg,⟨j,h₀ j (he j)⟩,h⟩

end
end ZilberPink.ComplexGerms.Resolution
