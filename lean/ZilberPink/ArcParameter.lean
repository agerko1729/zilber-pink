import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.Polynomial.Basic
import ZilberPink.CurveParameter
import ZilberPink.RegularGerm

/-!
# A common coordinate for finitely many holomorphic arcs

Choose a linear functional nonzero on each leading vector. After
reparametrization its increment on every varying arc is the same
positive power. The filters of the images are unchanged.
-/

namespace ZilberPink.ComplexGerms.Arc

open Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {x : E}

theorem power_inverse {n : ℕ} (hn : 0 < n) {z : ℂ} (hz : z ≠ 0) :
    ∃ q : ℂ → ℂ, AnalyticAt ℂ q (z ^ n) ∧ q (z ^ n) = z ∧
      (∀ᶠ t in 𝓝 z, q (t ^ n) = t) ∧ ∀ᶠ t in 𝓝 (z ^ n), q t ^ n = t := by
  have ha : AnalyticAt ℂ (fun t : ℂ => t ^ n) z := analyticAt_id.fun_pow _
  have hd : deriv (fun t : ℂ => t ^ n) z ≠ 0 := by
    rw [(hasDerivAt_pow n z).deriv]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr hn.ne') (pow_ne_zero _ hz)
  have hl := ha.hasStrictDerivAt.eventually_left_inverse hd
  exact ⟨_, ha.analyticAt_localInverse hd, hl.self_of_nhds, hl,
    ha.hasStrictDerivAt.eventually_right_inverse hd⟩

private theorem factored {f : ℂ → E} (hf : AnalyticAt ℂ f 0) (h₀ : f 0 = x) :
    ∃ (n : ℕ) (g : ℂ → E), 0 < n ∧ AnalyticAt ℂ g 0 ∧
      ((∀ᶠ t in 𝓝 0, f t = x) ∨ g 0 ≠ 0 ∧ ∀ᶠ t in 𝓝 0, f t - x = t ^ n • g t) := by
  by_cases hc : ∀ᶠ t in 𝓝 0, f t = x
  · exact ⟨1, fun _ => 0, Nat.zero_lt_one, analyticAt_const, .inl hc⟩
  have ha : AnalyticAt ℂ (fun t => f t - x) 0 := hf.sub analyticAt_const
  obtain ⟨n, g, hg, hg₀, he⟩ := ha.exists_eventuallyEq_pow_smul_nonzero_iff.mpr
    (by simpa only [sub_eq_zero] using hc)
  have hn : 0 < n := by
    apply Nat.pos_of_ne_zero
    intro h
    have := he.self_of_nhds
    rw [h₀, sub_self, h, pow_zero, one_smul] at this
    exact hg₀ this.symm
  exact ⟨n, g, hn, hg, .inr ⟨hg₀, by simpa only [sub_zero] using he⟩⟩

private theorem normalize {n : ℕ} {f g : ℂ → E} {L : E →L[ℂ] ℂ}
    (hn : 0 < n) (hf : AnalyticAt ℂ f 0) (h₀ : f 0 = x) (hg : AnalyticAt ℂ g 0) (hL : L (g 0) ≠ 0)
    (he : ∀ᶠ t in 𝓝 0, f t - x = t ^ n • g t) :
    ∃ c : ℂ → E, AnalyticAt ℂ c 0 ∧ c 0 = x ∧ map c (𝓝 0) = map f (𝓝 0) ∧
      ∀ᶠ t in 𝓝 0, L (c t - x) = t ^ n := by
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (L (g 0)) hn
  have hz₀ : z ≠ 0 := fun h => hL (by rw [← hz, h, zero_pow hn.ne'])
  obtain ⟨q, hq, hq₀, _, hqr⟩ := power_inverse hn hz₀
  rw [hz] at hq hq₀ hqr
  let G := L ∘ g
  have hG : AnalyticAt ℂ G 0 := (L.analyticAt _).comp hg
  let u := fun t => t * q (G t)
  have hqG : AnalyticAt ℂ (q ∘ G) 0 := hq.comp_of_eq hG rfl
  have hu : AnalyticAt ℂ u 0 := analyticAt_id.mul hqG
  have hu₀ : u 0 = 0 := zero_mul _
  have hd : deriv u 0 ≠ 0 := by
    have hh := ((hasDerivAt_id' (0 : ℂ)).mul hqG.differentiableAt.hasDerivAt).deriv
    change deriv u 0 = 1 * q (L (g 0)) + 0 * _ at hh
    rw [hh, one_mul, zero_mul, add_zero, hq₀]
    exact hz₀
  have hp : ∀ᶠ t in 𝓝 0, L (f t - x) = u t ^ n := by
    filter_upwards [he, hG.continuousAt.tendsto.eventually hqr] with t he hqr
    rw [he, map_smul, smul_eq_mul, show u t = t * q (G t) from rfl, mul_pow, hqr]
    rfl
  let v := hu.hasStrictDerivAt.localInverse _ _ _ hd
  have hv : AnalyticAt ℂ v 0 := by simpa only [hu₀] using hu.analyticAt_localInverse hd
  have hl : ∀ᶠ t in 𝓝 0, v (u t) = t := hu.hasStrictDerivAt.eventually_left_inverse hd
  have hv₀ : v 0 = 0 := by simpa only [hu₀] using hl.self_of_nhds
  have hm : map u (𝓝 0) = 𝓝 0 := by simpa only [hu₀] using hu.hasStrictDerivAt.map_nhds_eq hd
  refine ⟨f ∘ v, hf.comp_of_eq hv hv₀, (congrArg f hv₀).trans h₀, ?_, ?_⟩
  · calc
      map (f ∘ v) (𝓝 0) = map (f ∘ v) (map u (𝓝 0)) := by rw [hm]
      _ = map f (𝓝 0) := by rw [map_map]; exact map_congr (hl.mono fun t h => congrArg f h)
  · rw [← hm]
    change ∀ᶠ t in 𝓝 0, L (f (v (u t)) - x) = u t ^ n
    filter_upwards [hl, hp] with t hl hp
    rwa [hl]

variable [FiniteDimensional ℂ E] {ι : Type*} [Finite ι] {f : ι → ℂ → E}

theorem common_coordinate (hf : ∀ i, AnalyticAt ℂ (f i) 0) (h₀ : ∀ i, f i 0 = x) :
    ∃ (L : E →L[ℂ] ℂ) (N : ℕ) (c : ι → ℂ → E), 0 < N ∧ ∀ i,
      AnalyticAt ℂ (c i) 0 ∧ c i 0 = x ∧ map (c i) (𝓝 0) = map (f i) (𝓝 0) ∧
        ∀ᶠ t in 𝓝 0, c i t = x ∨ L (c i t - x) = t ^ N := by
  classical
  letI := Fintype.ofFinite ι
  choose n g hn hg he using fun i => factored (hf i) (h₀ i)
  let J := {i // g i 0 ≠ 0}
  obtain ⟨P, hP⟩ := Module.exists_dual_forall_apply_ne_zero (K := ℂ) (fun i : J => g i.val 0) Subtype.property
  let L := LinearMap.toContinuousLinearMap P
  let N := ∏ i, n i
  have hN : 0 < N := Finset.prod_pos fun i _ => hn i
  have hall (i) : ∃ c : ℂ → E, AnalyticAt ℂ c 0 ∧ c 0 = x ∧ map c (𝓝 0) = map (f i) (𝓝 0) ∧
        ∀ᶠ t in 𝓝 0, c t = x ∨ L (c t - x) = t ^ N := by
    rcases he i with h | ⟨h, he⟩
    · exact ⟨f i, hf i, h₀ i, rfl, h.mono fun _ h => .inl h⟩
    obtain ⟨u, hu, hu₀, hum, hue⟩ := normalize (L := L) (hn i) (hf i) (h₀ i) (hg i) (hP ⟨i, h⟩) he
    have hd : n i ∣ N := Finset.dvd_prod_of_mem n (Finset.mem_univ i)
    obtain ⟨k, hk⟩ := hd
    have hk₀ : 0 < k := Nat.pos_of_ne_zero fun h => hN.ne' (by rw [hk, h, mul_zero])
    let v := fun z : ℂ => z ^ k
    have hv : AnalyticAt ℂ v 0 := analyticAt_id.fun_pow _
    have hv₀ : v 0 = 0 := zero_pow hk₀.ne'
    have hvm : map v (𝓝 0) = 𝓝 0 :=
      map_nhds_parameter hk₀ (p := id) analyticAt_id rfl (by simp)
    refine ⟨u ∘ v, hu.comp_of_eq hv hv₀, (congrArg u hv₀).trans hu₀, by rw [← map_map, hvm, hum], ?_⟩
    have ht : Tendsto v (𝓝 0) (𝓝 0) := hvm.le
    filter_upwards [ht.eventually hue] with t ht
    exact .inr (ht.trans (by rw [hk, mul_comm, pow_mul]))
  choose c hc using hall
  exact ⟨L, N, c, hN, hc⟩

end ZilberPink.ComplexGerms.Arc
